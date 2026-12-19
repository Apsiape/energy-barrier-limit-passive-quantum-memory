import Barrier.LossScore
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

theorem loss_real {x y z : ℝ} (hm : 1 < m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ y) (he : a ≤ m * Real.log (y/x) + 1)
    (hc : Real.exp (-(1-2*(1/(2*m)))*a/2-8)^2 ≤ x⁻¹*z) :
    Real.log x - Real.log z ≤ 17 + m * ((Real.log y - Real.log z) - (Real.log x - Real.log z)) := by
  have hp := zero_lt_one.trans hm
  have hs : 0 ≤ 1/(2*m) := by positivity
  have hs' : 1/(2*m) ≤ 1/2 := (div_le_div_iff₀ (by positivity : (0:ℝ)<2*m)
    (by norm_num : (0:ℝ)<2)).mpr (by linarith only [hm])
  rw [exp_square,← Real.le_log_iff_exp_le (mul_pos (inv_pos.mpr hx) hz),
    Real.log_mul (inv_pos.mpr hx).ne' hz.ne',Real.log_inv] at hc
  have hn := Real.log_le_log hx hxy
  rw [Real.log_div hy.ne' hx.ne'] at he
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-2*(1/(2*m)) by linarith only [hs'])
  have hv := mul_le_of_le_one_left
    (add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hn)) zero_le_one)
    (show 1-2*(1/(2*m)) ≤ 1 by linarith only [hs])
  linarith only [hu.trans hv,hc]

theorem loss_step (ho : Optimal P Q H W k Φ) (ho' : Optimal R Q H W k Ψ)
    (hw : W.PosDef) (hk : 1 < k) (hr : P ⊆ R) (hK : Discards P Q K)
    (he : a ≤ k * Real.log (cost H (Ψ W) k / cost H (Φ W) k) + 1)
    (hc : let s := 1/(2*(k:ℝ))
          Real.exp (-(1-2*s)*a/2-8) < score K (density H (Φ W) k) H s) :
    loss H W k Φ ≤ 17 + k * (loss H W k Ψ - loss H W k Φ) := by
  have hp : 0 < (k:ℝ) := by positivity
  have hp' : 1 < (k:ℝ) := by exact_mod_cast hk
  have h₁ := cost_pos (ho.pd hw) H hp
  have h₂ := cost_pos (ho'.pd hw) H hp
  have h₃ := cost_pos hw H hp
  dsimp only at hc
  exact loss_real hp' h₁ h₂ h₃ (ho.monotone ho' hr) he
    ((pow_le_pow_left₀ (Real.exp_pos _).le hc.le 2).trans (score_optimal ho hw hk hK))

end Barrier.Nested


