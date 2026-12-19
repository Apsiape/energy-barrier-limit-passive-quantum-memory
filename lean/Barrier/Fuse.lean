import Barrier.ReadCost

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

/-- A changed specimen and an unchanged one, with both left systems first
and the two purifying systems last. -/
def fuse (X : Op ((A × B) × E)) (Y : Op ((C × D) × F)) :
    Op (((A × C) × B × D) × E × F) :=
  let e := Equiv.prodCongr (Equiv.prodProdProdComm A C B D) (Equiv.refl (E × F))
  (paired X Y).submatrix e e

theorem fuse_marginal (X : Op ((A × B) × E)) (Y : Op ((C × D) × F)) :
    dropR (fuse X Y) = paired (dropR X) (dropR Y) := by
  have he := paired_dropR X Y
  exact congrArg (fun T => T.submatrix (Equiv.prodProdProdComm A C B D)
    (Equiv.prodProdProdComm A C B D)) he

theorem fuse_state {X : Op ((A × B) × E)} {Y : Op ((C × D) × F)}
    (h : State X) (g : State Y) : State (fuse X Y) :=
  (h.paired_state g).relabel (Equiv.prodCongr (Equiv.prodProdProdComm A C B D) (Equiv.refl (E × F)))

theorem fuse_pure {X : Op ((A × B) × E)} {Y : Op ((C × D) × F)}
    (h : Pure X) (g : Pure Y) : Pure (fuse X Y) :=
  (h.paired_pure g).relabel (Equiv.prodCongr (Equiv.prodProdProdComm A C B D) (Equiv.refl (E × F)))

def unchanged (T : Op ((A × C) × E)) : Op (C × E) :=
  dropL (regroup T)

theorem fixed_marginal (P : POVM (E × F)) (X X' : Op ((A × B) × E))
    (Y : Op ((C × D) × F)) (hx : dropL X = dropL X') :
    unchanged (readLeft P (fuse X Y)) = unchanged (readLeft P (fuse X' Y)) := by
  have hm (M : Op ((A × B) × E)) (c c' : C) (i : Fin P.count) :
      unchanged (readLeft P (fuse M Y)) (c,i) (c',i) =
        ∑ d, ∑ e, ∑ f, P.effect i e f *
          (dropL M f.1 e.1 * Y ((c,d),f.2) ((c',d),e.2)) := by
    let Z (p : A × B) (d : D) (e f : E × F) :=
      P.effect i e f * (M (p,f.1) (p,e.1) * Y ((c,d),f.2) ((c',d),e.2))
    have order (G : A × B → D → ℂ) :
        (∑ a, ∑ j : B × D, G (a,j.1) j.2) = ∑ d, ∑ p, G p d := by
      conv_rhs => rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    rw [readLeft_blocks]
    simp only [unchanged,dropL,regroup,submatrix_apply,Equiv.prodAssoc_symm_apply,
      blockDiagonal_apply,ite_true,dropR,of_apply,steer,Finset.sum_mul,Finset.mul_sum]
    change (∑ a, ∑ j : B × D, ∑ e, ∑ f, Z (a,j.1) j.2 e f) = ∑ d, ∑ e, ∑ f, ∑ p, Z p d e f
    rw [order (fun p d => ∑ e, ∑ f, Z p d e f)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact Finset.sum_comm
  ext ⟨c,i⟩ ⟨c',j⟩ : 1
  by_cases hij : i = j
  · subst j
    rw [hm,hm,hx]
  · rw [readLeft_blocks,readLeft_blocks]
    simp [unchanged,dropL,regroup,blockDiagonal_apply,hij]

end Barrier
