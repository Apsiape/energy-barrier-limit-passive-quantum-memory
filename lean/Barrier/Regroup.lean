import Barrier.MixAlgebra

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem mix_flatten (ρ : Op (A × B)) (d t : ℕ) :
    LocalMix (copies (copies ρ d) t) (copies ρ (d*t)) := by
  let e : Fin t × Fin d ≃ Fin (d*t) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let f (X : Type) := (Equiv.arrowCongr e.symm (Equiv.refl X)).trans (Equiv.curry _ _ _)
  apply LocalMix.of_eq (f _) (f _)
  ext i j
  change (∏ x, ∏ y, ρ (i.1 (e (x,y)),i.2 (e (x,y))) (j.1 (e (x,y)),j.2 (e (x,y)))) =
    ∏ z, ρ (i.1 z,i.2 z) (j.1 z,j.2 z)
  rw [← Equiv.prod_comp e (fun z => ρ (i.1 z,i.2 z) (j.1 z,j.2 z)), Fintype.prod_prod_type]

theorem mix_separate (ρ : Op (A × B)) (σ : Op (C × D)) (t : ℕ) :
    LocalMix (copies (paired ρ σ) t) (paired (copies ρ t) (copies σ t)) := by
  apply LocalMix.of_eq (Equiv.arrowProdEquivProdArrow _ (fun _ => A) (fun _ => C)).symm
    (Equiv.arrowProdEquivProdArrow _ (fun _ => B) (fun _ => D)).symm
  ext i j
  change (∏ z, ρ (i.1.1 z,i.2.1 z) (j.1.1 z,j.2.1 z) *
    σ (i.1.2 z,i.2.2 z) (j.1.2 z,j.2.2 z)) = _
  rw [Finset.prod_mul_distrib]
  rfl

theorem mix_first (ρ : Op (A × B)) (t : ℕ) :
    LocalMix (copies ρ (t+1)) (paired ρ (copies ρ t)) := by
  apply LocalMix.of_eq (Fin.consEquiv (fun _ => A)) (Fin.consEquiv (fun _ => B))
  ext i j
  simp [localPerm,copies,paired,Fin.prod_univ_succ]

theorem mix_empty (ρ : Op (A × B)) (σ : Op (C × D)) :
    LocalMix (paired (copies ρ 0) σ) σ := by
  apply LocalMix.of_eq (Equiv.uniqueProd _ _).symm (Equiv.uniqueProd _ _).symm
  ext i j
  simp [localPerm,copies,paired]

theorem mix_batch {m : ℕ} (τ : Op (Registers A B m)) (η : Op (A × B)) (q d t : ℕ) :
    LocalMix (copies (batch τ η q d) t) (paired (copies τ (d*t)) (copies η ((q-m)*(d*t)))) := by
  rw [← Nat.mul_assoc (q-m)]
  exact (mix_separate _ _ _).trans (((mix_flatten τ d t).pairRight _).trans
    (LocalMix.pairLeft _ (mix_flatten η _ _)))

end Barrier


