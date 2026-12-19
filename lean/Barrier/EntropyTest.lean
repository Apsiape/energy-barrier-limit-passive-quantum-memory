import Barrier.EntropyWindow
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

theorem trial_transfer (hp : 10 ≤ p) (hl : ‖L‖ ≤ p) :
    2*Real.sqrt (trial p)*Real.sqrt (1+trial p)*‖L‖ ≤ 1 := by
  have h := trial_le hp
  have hv : trial p ≤ 1 := by
    apply h.2.2.1.le.trans
    rw [div_le_iff₀ (by linarith : 0 < 16*p)]
    linarith
  have hn : 0 < p := by linarith
  have ht : trial p*(8*p^2) ≤ 1 := by
    rw [trial,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr
      (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg p)]
  apply le_of_sq_le_sq _ zero_le_one
  apply le_trans (b := (2*Real.sqrt (trial p)*Real.sqrt (1+trial p)*p)^2)
  · gcongr
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt h.1.le,
    Real.sq_sqrt (by linarith [h.1] : 0 ≤ 1+trial p)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (by linarith : 1+trial p ≤ 2) (mul_nonneg h.1.le (sq_nonneg p)),ht]

theorem loss_mean (hη : State η) (hH : H.IsHermitian) (he : Cover (mean η H s law) ξ c)
    (ha : 0 ≤ a) (hp : 10 ≤ p) (hk : tailCost a ≤ trial p/8) (hc : c ≤ trial p/8)
    (hh : (averageOut R ξ).PosDef) (hl : Supported d Rᶜ L) (hb : ‖L‖ ≤ p)
    (P : Finset S) :
    let X := lossTest P (averageOut R ξ) L
    let f := fun u => reading (sqr η (phase H s u)) X
    Integrable f (window a) ∧ ‖∫ u, f u ∂window a‖ ≤ 1 := by
  intro X f
  have hv := (trial_le hp).1
  have hw : trial p ≤ 1 := by
    apply (trial_le hp).2.2.1.le.trans
    rw [div_le_iff₀ (by linarith : 0 < 16*p)]
    linarith
  have hm := (near_constant ha hv hw hk hc (show (0:ℝ) ≤ trial p/8 by positivity)).1
  have := window_prob hm
  have hf := observe_int hH η X s (window a)
  refine ⟨hf.1,?_⟩
  unfold f
  rw [hf.2]
  exact (loss_bound he.density (mean_state hη hH _ _) hv.le
    (window_cover hη hH he ha hv hw hk hc) hh hl P).trans (trial_transfer hp hb)


end Barrier.Multi


