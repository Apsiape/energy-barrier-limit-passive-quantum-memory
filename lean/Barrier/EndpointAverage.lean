import Barrier.OptimumTrace
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

theorem power_norm (hη : State η) (hm : 0 < m) :
    sn (exponent (1/(2*m))/2) (positivePower η (1+2*(1/(2*m)))) = 1 := by
  rw [exponent_eq hm,show 1+2*(1/(2*m)) = 1/(m/(m+1)) by field_simp]
  exact sn_root (by positivity) hη

theorem test_zero (W : Alg d) (s : ℝ) : test 0 W s = W := by
  simp [test,flow,NormedSpace.exp_zero]

theorem weighted_zero (η : Alg d) (s : ℝ) :
    Multi.weighted η 0 s = positivePower η (1+2*s) := by
  simp [Multi.weighted,flow,NormedSpace.exp_zero]

theorem avoid_powers (hs : Supported d Q W) (k : ℕ) : Supported d Q (W ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
  | succ k ih =>
    rw [pow_succ]
    exact support_prod ih hs

/-- The adjoint of full depolarization contracts the inverse moment.
The equality case of reverse Hölder for the averaged test is supported off Q. -/
theorem average_inverse (hw : W.PosDef) (hk : 1 < k) (Q : Finset S) :
    sn k (averageOut Q W)⁻¹ ≤ sn k W⁻¹ := by
  have := config_ne d
  let Z := averageOut Q W
  have hz : Z.PosDef := avg_positive Q hw
  let η := density 0 Z k
  let s : ℝ := 1/(2*(k:ℝ))
  let T := positivePower η (1+2*s)
  have hk' : 0 < (k:ℝ) := by positivity
  have hη : State η := density_state hz 0 hk
  have hs : Supported d Qᶜ T := by
    unfold T η s
    rw [density_power hz 0 (by omega),base,test_zero]
    exact avoid_powers (support_scalar (supported_inverse (avg_support _ _) hz.isUnit) _) _
  have he : (trace (T*W)).re = (cost 0 Z k)⁻¹ := by
    have hb := density_trace hz 0 hk
    dsimp only at hb
    rw [weighted_zero] at hb
    rw [← avg_fixed hs,avg_dual]
    exact hb
  have ht : T.PosSemidef := pp_nonneg hη.1 (by unfold s; positivity)
  have h := reverse_holder ht hw (by exact_mod_cast hk : 1 < (k:ℝ))
  rw [show sn (exponent (1/(2*(k:ℝ)))/2) T = 1 from power_norm hη hk',he,
    le_inv_mul_iff₀ (cost_pos hz 0 hk'),mul_one,cost,test_zero] at h
  exact h

end Barrier.Nested


