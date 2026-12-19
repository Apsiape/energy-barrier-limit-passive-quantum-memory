import Barrier.WeightFactor

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open Complex.HadamardThreeLines
open scoped ComplexConjugate
open Thermal
variable [Nonempty A] {H K W T D E σ : Op A} {s C ε : ℝ}


theorem near_pair (hd : D * E = 1) (hD : ‖D-1‖ ≤ ε) (he : ε ≤ 1/2) :
    ‖D‖ ≤ 1+2*ε ∧ ‖E‖ ≤ 1+2*ε := by
  have hn := (norm_nonneg _).trans hD
  have h₀ := norm_le_norm_sub_add D (1 : Op A)
  have h₁ := norm_le_norm_sub_add E (1 : Op A)
  have h₂ : ‖E-1‖ ≤ ε*‖E‖ := by
    rw [norm_sub_rev,show (1:Op A)-E = (D-1)*E by rw [Matrix.sub_mul,hd,Matrix.one_mul]]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rw [norm_one] at h₀ h₁
  have hu : ‖E‖ ≤ 2 := by nlinarith [norm_nonneg E]
  constructor
  · linarith
  · nlinarith

theorem kick_near (hw : W ∈ unitary (Op A)) (hs : ‖kick K s W - 1‖ ≤ ε)
    (he : ε ≤ 1/2) :
    ‖kick K s W‖ ≤ 1+2*ε ∧ ‖kick K s Wᴴ‖ ≤ 1+2*ε := by
  apply near_pair _ hs he
  rw [← kick_product,show W*Wᴴ = 1 from hw.2,kick_id]

theorem forward_factor (hw : W ∈ unitary (Op A)) (K T M : Op A) (s : ℝ) :
    M * boltz s K * kick K s W * (boltz (-s) K * Wᴴ * T) = M*T := by
  rw [kick]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (boltz s K) (boltz (-s) K),boltz_cancel,Matrix.one_mul,
    ← Matrix.mul_assoc (boltz s K) (boltz (-s) K),boltz_cancel,Matrix.one_mul,
    ← Matrix.mul_assoc W Wᴴ,show W*Wᴴ = 1 from hw.2,Matrix.one_mul]

theorem backward_factor (hw : W ∈ unitary (Op A)) (ht : T.PosDef) (K M : Op A) (s : ℝ) :
    M * positivePower T s * (flow (-QIT.mlog T) s * W * boltz s K) * kick K s Wᴴ =
      M * boltz s K := by
  rw [kick,pp_flow ht]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow _ _) (flow _ _),flow_redo,Matrix.one_mul,
    ← Matrix.mul_assoc (boltz s K) (boltz (-s) K),boltz_cancel,Matrix.one_mul,
    ← Matrix.mul_assoc W Wᴴ,show W*Wᴴ = 1 from hw.2,Matrix.one_mul]

theorem sn_change (hp : 1 < p) (hx : ‖X‖ ≤ 1+2*ε) (hy : ‖Y‖ ≤ 1+2*ε)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2) (M : Op A) : sn p (M*X*Y) ≤ (1+6*ε)*sn p M := by
  have hn := (norm_nonneg _).trans hx
  apply (sn_mul_right hp _ _).trans
  apply (mul_le_mul ((sn_mul_right hp _ _).trans (mul_le_mul_of_nonneg_left hx
    (nonneg _ _))) hy (norm_nonneg _) (mul_nonneg (nonneg _ _) hn)).trans
  rw [mul_assoc,mul_comm (sn p M)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(norm_nonneg _).trans hx]) (nonneg _ _)

end Schatten
end Barrier

