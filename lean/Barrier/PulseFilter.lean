import Barrier.ThermalCutFlow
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


def timePart (t : ℝ) : Measure ℝ := volume.restrict (Set.uIoc 0 t)

def phase (t : ℝ) (_ : ℝ) : ℂ := if 0 ≤ t then Complex.I else -Complex.I

theorem phase_norm_one (t x : ℝ) : ‖phase t x‖ = 1 := by unfold phase; split <;> simp

theorem phase_int (t : ℝ) : Integrable (phase t) (timePart t) :=
  (Continuous.intervalIntegrable (show Continuous (phase t) from continuous_const)
    (μ := volume) 0 t).def'

theorem phase_moment (t v : ℝ) :
    Integrable (fun x : ℝ => ‖phase t x‖ * Real.exp (v*|x|)) (timePart t) := by
  simp only [phase_norm_one,one_mul]
  exact (Continuous.intervalIntegrable (by fun_prop : Continuous (fun x : ℝ =>
    Real.exp (v*|x|))) (μ := volume) 0 t).def'

theorem pulse_filter (H X : Alg d) (t : ℝ) :
    pulse H X t = filtered (timePart t) (phase t) H X := by
  unfold filtered timePart pulse phase
  by_cases ht : 0 ≤ t
  · simp only [ite_eq_left ht,Set.uIoc_of_le ht,intervalIntegral.integral_of_le ht]
  simp only [ite_eq_right ht,Set.uIoc_of_ge (not_le.mp ht).le,
    intervalIntegral.integral_of_ge (not_le.mp ht).le,neg_smul,integral_neg]

theorem phase_price (t : ℝ) (hv : 0 ≤ v) :
    LightCone.moment (timePart t) (phase t) v ≤ Real.exp ((v+1)*|t|) := by
  let f (x : ℝ) := ‖phase t x‖ * Real.exp (v*|x|)
  have hf : Integrable f (timePart t) := phase_moment _ _
  have hc : Integrable (fun _ : ℝ => Real.exp (v*|t|)) (timePart t) :=
    (Continuous.intervalIntegrable continuous_const (μ := volume) 0 t).def'
  apply le_trans (b := ∫ _x : ℝ, Real.exp (v*|t|) ∂(timePart t))
  · refine integral_mono_ae hf hc ?_
    unfold timePart
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    have he : |x| ≤ |t| := by
      have hg := Set.uIoc_subset_uIcc hx
      rcases le_total 0 t with ht|ht
      · rw [Set.uIcc_of_le ht] at hg
        rw [abs_of_nonneg hg.1,abs_of_nonneg ht]
        exact hg.2
      rw [Set.uIcc_of_ge ht] at hg
      rw [abs_of_nonpos hg.2,abs_of_nonpos ht]
      exact neg_le_neg hg.1
    rw [phase_norm_one,one_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left he hv
  rw [timePart,setIntegral_const,measureReal_def,Real.volume_uIoc,
    ENNReal.toReal_ofReal (abs_nonneg _),sub_zero,smul_eq_mul,
    add_mul,one_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|]) (Real.exp_pos _).le

end Barrier.Thermal

