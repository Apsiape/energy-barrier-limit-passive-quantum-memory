import Barrier.Truncate

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

def localPerm (ρ : Op (A × B)) (a : C ≃ A) (b : D ≃ B) :=
  ρ.submatrix (Equiv.prodCongr a b) (Equiv.prodCongr a b)

/-- A classical mixture of local basis changes. The two parties use
the same random index, including for simultaneous permutations. -/
def LocalMix (ρ : Op (A × B)) (σ : Op (C × D)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (a : J → C ≃ A) (b : J → D ≃ B),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ ∑ j, p j • localPerm ρ (a j) (b j) = σ

theorem dropR_localPerm (ρ : Op (A × B)) (a : C ≃ A) (b : D ≃ B) :
    dropR (localPerm ρ a b) = (dropR ρ).submatrix a a := by
  ext x y
  exact Fintype.sum_equiv b _ _ (fun _ => rfl)

theorem loss_reindex (p : ℝ) (ρ : Op (A × B)) (T : Op A) (a : C ≃ A) (b : D ≃ B) :
    mass (dropR (p • localPerm ρ a b) * (1 - T.submatrix a a)) =
      p * mass (dropR ρ * (1-T)) := by
  have ht : 1 - T.submatrix a a = (1-T).submatrix a a := by
    change 1 - QIT.reindexHom a T = QIT.reindexHom a (1-T)
    rw [map_sub,map_one]
  rw [show dropR (p • localPerm ρ a b) = p • dropR (localPerm ρ a b) from QIT.ptrR_rsmul _ _,
    dropR_localPerm,ht,Matrix.smul_mul,submatrix_mul_equiv,mass,trace_smul,
    QIT.trace_submatrix_equiv',Complex.real_smul,Complex.re_ofReal_mul]
  rfl

theorem Concentrated.mix {ρ : Op (A × B)} {σ : Op (C × D)} {r u : ℝ}
    (h : Concentrated ρ r u) (hm : LocalMix ρ σ) : Concentrated σ r u := by
  classical
  obtain ⟨I,fi,di,V,T,hv,ht,hu⟩ := h
  obtain ⟨J,fj,p,a,b,hp,hs,he⟩ := hm
  let v (x : J × I) (y : C × D) := V (a x.1 y.1,b x.1 y.2) x.2
  let W := branches (fun x : J × I => p x.1) v
  let R (x : J × I) := (T x.2).submatrix (a x.1) (a x.1)
  have hx (x : J × I) : columnState W x =
      p x.1 • localPerm (columnState V x.2) (a x.1) (b x.1) :=
    branch_scale (p := fun x : J × I => p x.1) (fun i => hp _) v x
  refine ⟨J × I,inferInstance,inferInstance,W,R,?_,?_,?_⟩
  · rw [← column_sum,Fintype.sum_prod_type,← he,← hv,← column_sum]
    simp_rw [hx]
    ext i j
    simp [localPerm,Matrix.sum_apply,Finset.smul_sum]
  · intro x
    refine ⟨((ht _).1.posSemidef.submatrix _).nonneg,?_,?_⟩
    · have hi := ((sub_nonneg.mpr (ht x.2).2.1).posSemidef.submatrix (a x.1)).nonneg
      change 0 ≤ QIT.reindexHom (a x.1) (1 - T x.2) at hi
      rw [map_sub,map_one] at hi
      exact sub_nonneg.mp hi
    · unfold R
      rw [mass,QIT.trace_submatrix_equiv']
      exact (ht _).2.2
  · rw [loss,Fintype.sum_prod_type]
    simp only [hx,R,loss_reindex,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
    exact hu

end Barrier


