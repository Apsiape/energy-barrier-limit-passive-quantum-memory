import Barrier.TubeFlow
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

theorem right_reversed (hg : Continuous G) (t : ℝ) :
    rightFlow G t * leftFlow (-G) t = 1 := by simpa only [neg_neg] using inverse_flow hg.neg t

theorem flow_right_split (hg : Continuous G) (hg' : Continuous G')
    (hs : ∀ u, Supported d P (G u)) (hs' : ∀ u, Supported d Q (G' u))
    (hd : Disjoint P Q) (t : ℝ) :
    rightFlow (G+G') t = rightFlow G t * rightFlow G' t := by
  have hf : leftFlow (-(G+G')) t = leftFlow (-G') t * leftFlow (-G) t := by
    rw [neg_add_rev]
    apply flow_left_split hg'.neg hg.neg _ _ hd.symm
    · intro u; simpa using supported_scale (hs' u) (-1)
    intro u; simpa using supported_scale (hs u) (-1)
  have he : rightFlow G t * rightFlow G' t * leftFlow (-(G+G')) t = 1 := by
    rw [hf,mul_assoc,← mul_assoc (rightFlow G' t),right_reversed hg',one_mul,right_reversed hg]
  exact (left_inv_eq_right_inv (right_reversed (hg.add hg') t) (mul_eq_one_comm.mp he))

theorem evolve_separate {H D X : Op ι} (h : Commute H D) (g : Commute D X) (t : ℝ) :
    LightCone.evolve (H+D) X t = LightCone.evolve H X t := by
  simp only [LightCone.evolve,wave_eq,Complex.ofReal_neg,neg_mul]
  exact cKick_detach h g _

theorem integral_separate {H D X : Op ι} (h : Commute H D) (g : Commute D X) (y : ℝ) :
    cutIntegral y (H+D) X = cutIntegral y H X := by
  simp only [cutIntegral,pulse,evolve_separate h g]

theorem local_integral (hh : H.IsHermitian) (hH : Supported d P H)
    (hx : Supported d P X) (hy : |y| ≤ 1/2) :
    Supported d P (cutIntegral y H X) := by
  have he (t : ℝ) : Supported d P (LightCone.evolve H X t) :=
    support_prod (support_prod (wave_support hH t) hx) (wave_support hH (-t))
  have hp (t : ℝ) : Supported d P (pulse H X t) := by
    rw [pulse_filter]
    refine integral_support (integrable_evolve hh (phase_int t) X) fun s => ?_
    exact support_iff_miss.mpr fun x h i j => (support_iff_miss.mp (he s) x h i j).smul_left _
  refine integral_support (pulse_integrable hh X hy) fun t => ?_
  exact support_iff_miss.mpr fun x h i j => (support_iff_miss.mp (hp t) x h i j).smul_left _

theorem genA_inside (hh : H.IsHermitian) (hv : X.IsHermitian)
    (hH : Supported d P H) (hx : Supported d P X) (t : ℝ) :
    Supported d P (genA H X t) := by
  have he := segment_herm hh hv t
  rw [genA,generator_A he]
  exact local_integral he (support_add hH (supported_scale hx t)) hx (by norm_num)

theorem genB_inside (hh : H.IsHermitian) (hv : X.IsHermitian)
    (hH : Supported d P H) (hx : Supported d P X) (t : ℝ) :
    Supported d P (genB H X t) := by
  have he := segment_herm hh hv t
  rw [genB,generator_B he]
  simpa using supported_scale (local_integral he (support_add hH (supported_scale hx t))
    hx (by norm_num : |(1/2:ℝ)| ≤ 1/2)) (-1)

end Barrier.Thermal

