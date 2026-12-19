import Barrier.AttachRead

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]


open Shell Shell.Register Shell.Plane Assembly
variable {ρ : Op (A × Config d)} {p : ℝ}

def jointTests (p : ℝ) (F : Tests d) (K : Alg d) (ρ : Op (A × Config d)) :=
  squareTests p F K Finset.univ (target p ((1 : Op A) ⊗ₖ K) ρ)

theorem attached_sum (hp : 0 < p) (F : Tests d) (K : Alg d) (hρ : State ρ) :
    testSum p (tests A F) (liftOp A d K) (QIT.reindexHom (split A d) ρ) (here Finset.univ) =
      jointTests p F K ρ := by
  let M := target p ((1 : Op A) ⊗ₖ K) ρ
  have ht : target p (liftOp A d K) (QIT.reindexHom (split A d) ρ) =
      QIT.reindexHom (split A d) M := target_relabel _ hρ _ _
  unfold testSum
  rw [ht]
  unfold jointTests squareTests testSquare here
  rw [Finset.sum_image (Option.some_injective S).injOn]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← lift_letter A F x k]
  exact congrArg (fun r : ℝ => r^2)
    (test_relabel (split A d) hp ((1 : Op A) ⊗ₖ K) ((1 : Op A) ⊗ₖ letter F x k) M)

open Grid.Layout

theorem joint_record {n : ℕ} {C₀ c₀ Y ε : ℝ}
    (e : Static.Estimate (budget μ) C₀ c₀ n)
    (hw : 0 < width c₀ (2+n)) (hs : 300*width c₀ (2+n) ≤ n)
    (hp : 0 < exponent (budget μ) C₀ c₀ (2+n))
    (hL : 0 < L) (hl : LocalBounds μ L periodic loc h) (F : Tests d)
    (hρ : State ρ) (he : 0 < ε) (hy : 0 ≤ Y)
    (ht : jointTests (exponent (budget μ) C₀ c₀ (2+n)) F (μ.β • energy h) ρ ≤ (L:ℝ)^μ.D * Y) :
    Recorded ρ ((L:ℝ)^μ.D * density (budget μ) L n C₀ c₀ Y ε) := by
  let a : Point μ L := fun _ => ⟨0,hL⟩
  have hr : State (QIT.reindexHom (split A d) ρ) := hρ.relabel _
  have hk : (budget μ).β • energy (terms A h) = liftOp A d (μ.β • energy h) := by
    rw [terms_energy,lift_real]
    rfl
  have hf := (attached_sum hp F _ hρ).trans_le ht
  rw [← hk] at hf
  have hc := density_bound e hw hs (physical_sites A hl a) (tests A F) hr he hy hf
    (sysRead A d) (refRead A d)
  rw [ref_restore] at hc
  exact hc

end Ancilla
end Barrier

