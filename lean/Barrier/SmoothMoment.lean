import Barrier.SmoothPower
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

variable {δ : ℝ}


theorem power_mono (h : X.PosSemidef) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : X ≤ Y) : positivePower X p ≤ positivePower Y p := by
  have hy := h.nonneg.trans he
  rw [positivePower,positivePower,← CFC.rpow_eq_cfc_real h.nonneg,← CFC.rpow_eq_cfc_real hy]
  exact CFC.rpow_le_rpow ⟨hp,hp'⟩ he

theorem score_moment (h : X.PosSemidef) (hp : 0 < p) :
    sn p (CFC.sqrt X)^p = (trace (positivePower X (p/2))).re := by
  rw [sn_trace_pos hp (CFC.sqrt_nonneg X).posSemidef,sqrt_power h,pp_mul h (by norm_num) hp.le,
    show 1/2*p = p/2 by ring]

theorem moment_le (h : X.PosSemidef) (g : Y.PosSemidef) (hp : 0 < p) (ht : p ≤ 2)
    (hb : 0 ≤ b) (he : X ≤ Y+b • (1:Op A)) :
    sn p (CFC.sqrt X)^p ≤ sn p (CFC.sqrt Y)^p + b^(p/2)*Fintype.card A := by
  have hu : 0 ≤ p/2 := by positivity
  have hv : p/2 ≤ 1 := by linarith
  have hh := trace_order ((power_mono h hu hv he).trans (shift_power g hu hv hb))
  rw [trace_add,trace_smul,trace_one,Complex.real_smul,Complex.add_re,
    Complex.re_ofReal_mul,Complex.natCast_re] at hh
  rw [score_moment h hp,score_moment g hp]
  exact hh


end Barrier.Multi


