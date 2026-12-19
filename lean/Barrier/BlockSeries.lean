import Barrier.BlockGrowth
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

variable {z : ℂ}

def turn (K : Alg d) (z : ℂ) : Alg d →L[ℂ] Alg d :=
  (ContinuousLinearMap.mul ℂ _ (flow K z)).comp
    ((ContinuousLinearMap.mul ℂ _).flip (flow K (-z)))

theorem turn_apply (K : Alg d) (z : ℂ) (T : Alg d) :
    turn K z T = cKick K z T := by
  change flow K z * (T * flow K (-z)) = _
  rw [← Matrix.mul_assoc]; rfl

theorem Growth.term (hφ : Growth a φ v c) (hv : 0 < v) (hc : 0 ≤ c)
    (hh : ActiveBound a β h) (n k : ℕ) (hs : P.card ≤ (k+1)*a.m₀)
    (hx : Localizes P T) (hu : 0 ≤ u) (ht : ProductBound T u) (z : ℂ) :
    ‖φ (complexTerm (β • energy h) z T n)‖ ≤
      ((n+k).choose k:ℝ)*(‖z‖*speed a*v)^n * (v^(k+1)*u*c) := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hk : 0 < (k.factorial : ℝ) := by positivity
  have he : ((n+k).factorial:ℝ) =
      ((n+k).choose k:ℝ)*n.factorial*k.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  rw [complexTerm,← Complex.coe_smul,map_smul,map_smul,norm_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity), norm_pow]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_left_comm,mul_left_comm (k.factorial:ℝ)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hφ.iterate hv hc hh n k P hs T hx u hu ht) (by positivity : 0 ≤ ‖z‖^n))
      (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)).trans_eq
  rw [he]
  field_simp
  simp only [pow_add,mul_pow,pow_one]
  ring

theorem Growth.next (hφ : Growth a φ v c) (hv : 0 < v) (hc : 0 ≤ c)
    (hh : ActiveBound a β h) (hz : ‖z‖*speed a*v < 1) :
    Growth a (φ.comp (turn (β • energy h) z)) (v/(1-‖z‖*speed a*v)) c := by
  intro k P hs T hx u hu ht
  rw [ContinuousLinearMap.comp_apply,turn_apply]
  have hh' := speed_pos a
  have hr : ‖‖z‖*speed a*v‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have ht' := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_right (v^(k+1)*u*c)
  apply ((φ.hasSum (cKick_series (β • energy h) z T)).norm_le_of_bounded ht'
    (fun n => hφ.term hv hc hh n k hs hx hu ht z)).trans_eq
  rw [div_pow]
  ring

end Barrier.Block


