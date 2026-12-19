import Barrier.MultiDominate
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

theorem smooth_line {f : ℂ → Alg d} (hf : Differentiable ℂ f) (s : ℝ) :
    (∀ v, HasDerivAt (f ∘ Circuit.point s) (deriv (f ∘ Circuit.point s) v) v) ∧
    Continuous (deriv (f ∘ Circuit.point s)) := by
  have hd (v : ℝ) := (hf _).hasDerivAt.scomp v (Circuit.point_deriv s v)
  refine ⟨fun v => (hd v).differentiableAt.hasDerivAt,?_⟩
  rw [show deriv (f ∘ Circuit.point s) =
      fun v => (-2*(s:ℂ)*Complex.I) • deriv f (Circuit.point s v) from
    funext fun v => (hd v).deriv]
  exact (continuous_const (y := -2*(s:ℂ)*Complex.I)).smul (hf.deriv.continuous.comp
    (continuous_iff_continuousAt.mpr fun v => (Circuit.point_deriv s v).continuousAt))

theorem phase_eq (H : Alg d) (s : ℝ) :
    phase H s = (fun z : ℂ => flow H (z-s)) ∘ Circuit.point s := by
  ext v : 1
  rw [phase,Function.comp_apply,Circuit.point]
  congr 1
  push_cast
  ring

theorem phase_unit (hh : H.IsHermitian) (s v : ℝ) :
    phase H s v ∈ unitary (Alg d) := flow_unitary hh (by simp)

theorem phase_control (h : State η) (hh : H.IsHermitian) (s : ℝ) (ht : a ≤ b) :
    Controls η (phase H s) a b (1+(b-a)*(1+(2*|s| *‖H‖)^2)) := by
  have := config_ne d
  have hf (z : ℂ) : HasDerivAt (fun w => flow H (w-s)) (H*flow H (z-s)) z := by
    simpa [Function.comp_def,flow] using
      (hasDerivAt_exp_smul_const' H (z-s)).scomp z ((hasDerivAt_id' z).sub_const (s:ℂ))
  obtain ⟨hd,hc⟩ := smooth_line (fun z => (hf z).differentiableAt) s
  rw [phase_eq]
  refine (control (u := 1) (v := 2*|s| *‖H‖) h hd hc ht ?_).mono (by simp)
  intro v _
  have hu := CStarRing.norm_of_mem_unitary (phase_unit hh s v)
  rw [phase_eq,Function.comp_apply] at hu
  refine ⟨hu.le,?_⟩
  rw [((hf _).scomp v (Circuit.point_deriv s v)).deriv,norm_smul,Circuit.slope_norm]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq (by rw [hu,mul_one])) (by positivity)

end Barrier.Multi


