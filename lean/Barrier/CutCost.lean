import Barrier.PulseSupport
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}


def localPrice (μ : Micro) (P : Finset S) (q y : ℝ) :=
  let b := uniformBounds μ
  frontCost b P q * LightCone.moment volume (lineK y) (speed b (q+1) μ.r+1)

def comparePrice (μ : Micro) (P : Finset S) (q y : ℝ) :=
  let b := uniformBounds μ
  listCost b P * LightCone.moment volume (lineK y) (speed b q μ.r+1+1)

theorem cut_cost (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hne : P.Nonempty) (hx : Supported d P X) (hq : 0 ≤ q) (hy : |y| ≤ 1/2) :
    shellCost (balls periodic loc R P) (cutIntegral y (μ.β • energy h) X) q L ≤
      localPrice μ P q y * ‖X‖ := by
  let b := uniformBounds μ
  let v := speed b (q+1) μ.r + 1
  let C := frontCost b P q
  have hm : Integrable (fun t : ℝ => ‖lineK y t‖ * Real.exp (v*|t|)) := cutKernel_moment hy v
  let f := fun t : ℝ => C * (‖lineK y t‖ * Real.exp (v*|t|)) * ‖X‖
  have hf : Integrable f := (hm.const_mul C).mul_const _
  apply le_trans (b := ∫ t, f t)
  · refine integral_shell_bound (pulse_integrable (energy_herm _ _) X hy) hf fun t => ?_
    rw [shell_smul]
    apply (mul_le_mul_of_nonneg_left (pulse_cost hl hp hne hx hq t) (norm_nonneg _)).trans_eq
    unfold f C v b
    ring
  unfold f
  rw [integral_mul_const,integral_const_mul]
  exact le_rfl

theorem cut_compare (hl : Physical μ L periodic loc h R) (hg : Physical μ L periodic loc h' R)
    (hp : P ⊆ R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j) (hy : |y| ≤ 1/2) :
    ‖cutIntegral y (μ.β • energy h) X - cutIntegral y (μ.β • energy h') X‖ ≤
      comparePrice μ P q y * ‖X‖ * Real.exp (-q*j) := by
  let b := uniformBounds μ
  let v := speed b q μ.r+1+1
  let C := listCost b P
  have hm : Integrable (fun t : ℝ => ‖lineK y t‖ * Real.exp (v*|t|)) := cutKernel_moment hy v
  let f := fun t : ℝ => C * (‖lineK y t‖ * Real.exp (v*|t|)) * ‖X‖ * Real.exp (-q*j)
  have hf : Integrable f := ((hm.const_mul C).mul_const _).mul_const _
  have hh := pulse_integrable (energy_herm h μ.β) X hy
  have hh' := pulse_integrable (energy_herm h' μ.β) X hy
  rw [cutIntegral,cutIntegral,← integral_sub hh hh']
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b := ∫ t, f t)
  · refine integral_mono (hh.sub hh').norm hf fun t => ?_
    dsimp only
    rw [← smul_sub,norm_smul]
    apply (mul_le_mul_of_nonneg_left (pulse_compare hl hg hp he hx hq hj t)
      (norm_nonneg _)).trans_eq
    unfold f C v b
    ring
  unfold f
  rw [integral_mul_const,integral_mul_const,integral_const_mul]
  exact le_rfl

end Barrier.Thermal

