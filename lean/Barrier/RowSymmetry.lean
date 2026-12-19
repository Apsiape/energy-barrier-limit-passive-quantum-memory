import Barrier.DeficitBound

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


def reorder (X : Op (Fin N → A)) (e : Equiv.Perm (Fin N)) :=
  X.submatrix (permRow A e) (permRow A e)

def SymmetricFamily (X : J → Op (Fin N → A)) : Prop :=
  ∀ (e : Equiv.Perm (Fin N)) (f : Op (Fin N → A) → ℝ),
    ∑ z, f (reorder (X z) e) = ∑ z, f (X z)

abbrev Partition (q k N : ℕ) := Fin q ⊕ Fin k ≃ Fin N

def assemble (e : Partition q k N) (A : Type) :
    ((Fin q → A) × (Fin k → A)) ≃ (Fin N → A) :=
  (Equiv.sumArrowEquivProdArrow _ _ A).symm.trans (Equiv.arrowCongr e (Equiv.refl _))

def cutRows (e : Partition q k N) (X : Op (Fin N → A)) :=
  X.submatrix (assemble e A) (assemble e A)

theorem assemble_l (e : Partition q k N) (x : (Fin q → A) × (Fin k → A)) (i : Fin q) :
    assemble e A x (e (.inl i)) = x.1 i := by simp [assemble]; rfl

theorem assemble_r (e : Partition q k N) (x : (Fin q → A) × (Fin k → A)) (i : Fin k) :
    assemble e A x (e (.inr i)) = x.2 i := by simp [assemble]; rfl

theorem cut_reorder (X : Op (Fin N → A)) (e : Partition q k N) (p : Equiv.Perm (Fin N)) :
    cutRows e (reorder X p) = cutRows (e.trans p) X := by
  have he (x : (Fin q → A) × (Fin k → A)) :
      permRow A p (assemble e A x) = assemble (e.trans p) A x := by
    funext i
    obtain ⟨i,rfl⟩ := (e.trans p).surjective i
    cases i <;> simp [permRow,assemble]
  ext i j
  simp [cutRows,reorder,he]

theorem cut_left_perm (X : Op (Fin N → A)) (e : Partition q k N) (p : Equiv.Perm (Fin q)) :
    cutRows ((Equiv.sumCongr p (Equiv.refl _)).trans e) X =
      localPerm (cutRows e X) (permRow A p) (Equiv.refl _) := by
  have he (x : (Fin q → A) × (Fin k → A)) :
      assemble ((Equiv.sumCongr p (Equiv.refl _)).trans e) A x =
        assemble e A (permRow A p x.1,x.2) := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp [permRow,assemble] <;> rfl
  ext i j
  simp [cutRows,localPerm,he,Prod.map]

theorem SymmetricFamily.same_cut {X : J → Op (Fin N → A)} (h : SymmetricFamily X)
    (e d : Partition q k N) (f : Op ((Fin q → A) × (Fin k → A)) → ℝ) :
    ∑ z, f (cutRows e (X z)) = ∑ z, f (cutRows d (X z)) := by
  have hh := h (d.symm.trans e) (fun Y => f (cutRows d Y))
  have he : d.trans (d.symm.trans e) = e := by ext i; simp
  simpa only [cut_reorder,he] using hh

def afterRows (X : J → Op (Fin N → A)) (e : Partition q k N) (P : POVM (Fin k → A)) :=
  fun x : J × Fin P.count => steer (cutRows e (X x.1)) (P.effect x.2)

theorem after_positive {X : J → Op (Fin N → A)} (hx : ∀ z, (X z).PosSemidef)
    (e : Partition q k N) (P : POVM (Fin k → A)) (x) :
    (afterRows X e P x).PosSemidef :=
  steer_positive ((hx _).submatrix _) P _

theorem after_state {X : J → Op (Fin N → A)} (hs : State (∑ z, X z))
    (e : Partition q k N) (P : POVM (Fin k → A)) :
    State (∑ x, afterRows X e P x) := by
  rw [Fintype.sum_prod_type]
  simp only [afterRows,steer_sum,← dropR_sum]
  have he : ∑ z, cutRows e (X z) = cutRows e (∑ z, X z) := by
    ext i j; simp [cutRows,Matrix.sum_apply]
  rw [he]
  exact (hs.relabel _).left

theorem SymmetricFamily.after {X : J → Op (Fin N → A)} (h : SymmetricFamily X)
    (e : Partition q k N) (P : POVM (Fin k → A)) :
    SymmetricFamily (afterRows X e P) := by
  intro p f
  let d := (Equiv.sumCongr p (Equiv.refl _)).trans e
  have hh := h.same_cut d e (fun Z => ∑ w, f (steer Z (P.effect w)))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have he (Z : Op ((Fin q → A) × (Fin k → A))) (w) :
      steer (localPerm Z (permRow A p) (Equiv.refl _)) (P.effect w) =
        reorder (steer Z (P.effect w)) p := rfl
  simpa only [afterRows,d,cut_left_perm,he] using hh

end Barrier


