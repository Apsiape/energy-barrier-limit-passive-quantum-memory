import Barrier.FarTerms
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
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



variable {G : Alg d}

def echo (H G X : Alg d) (t : ℝ) :=
  wave G (-t) * LightCone.evolve H X t * wave G t

theorem echo_deriv (H G X : Alg d) (t : ℝ) :
    HasDerivAt (echo H G X)
      (Complex.I • (wave G (-t) * bracket (H-G) (LightCone.evolve H X t) * wave G t)) t := by
  convert! ((wave_deriv_neg G t).mul (evolve_deriv H X t)).mul (wave_deriv G t) using 1
  simp only [Pi.mul_apply,bracket,neg_mul,smul_mul_assoc,mul_smul_comm,← smul_neg,← smul_add]
  congr 1
  simp only [sub_mul,mul_sub,mul_assoc,add_mul,neg_mul]
  abel

theorem wave_cancel (H : Alg d) (t : ℝ) : wave H (-t) * wave H t = 1 := by
  rw [wave_eq,wave_eq,← flow_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,flow_zero]

theorem echo_norm (hg : G.IsHermitian) (H X : Alg d) (t : ℝ) :
    ‖echo H G X t - echo H G X 0‖ =
      ‖LightCone.evolve H X t - LightCone.evolve G X t‖ := by
  rw [← evolve_norm hg (LightCone.evolve H X t - LightCone.evolve G X t) (-t)]
  have hr : wave G (-t) * LightCone.evolve G X t * wave G t = X := by
    rw [evolve,← Matrix.mul_assoc _ _ (wave G (-t)),← Matrix.mul_assoc,wave_cancel,Matrix.one_mul,
      Matrix.mul_assoc,wave_cancel,Matrix.mul_one]
  rw [evolve,neg_neg,Matrix.mul_sub,Matrix.sub_mul,hr]
  simp only [echo,evolve_zero,neg_zero,wave_zero,Matrix.one_mul,Matrix.mul_one]

theorem comparison_time (hg : G.IsHermitian) (H X : Alg d) (t C : ℝ)
    (he : ∀ u : ℝ, |u| ≤ |t| → ‖bracket (H-G) (LightCone.evolve H X u)‖ ≤ C) :
    ‖LightCone.evolve H X t - LightCone.evolve G X t‖ ≤ C * |t| := by
  have h0 : (0:ℝ) ∈ Set.Icc (-|t|) |t| := abs_le.mp (by simp)
  have ht : t ∈ Set.Icc (-|t|) |t| := abs_le.mp le_rfl
  have hb : ∀ u ∈ Set.Icc (-|t|) |t|, ‖deriv (echo H G X) u‖ ≤ C := by
    intro u hu
    rw [(echo_deriv H G X u).deriv,norm_smul,Complex.norm_I,one_mul]
    have hh := evolve_norm hg (bracket (H-G) (LightCone.evolve H X u)) (-u)
    rw [evolve,neg_neg] at hh
    exact hh.le.trans (he u (abs_le.mpr hu))
  have hs := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (echo_deriv H G X u).differentiableAt) hb h0 ht
  rwa [echo_norm hg,sub_zero,Real.norm_eq_abs] at hs

end Barrier.LightCone

