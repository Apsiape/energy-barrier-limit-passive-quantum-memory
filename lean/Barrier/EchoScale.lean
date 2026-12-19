import Barrier.RadialPair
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

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

def rescale (s : ℝ) (G : ℝ → Op ι) (x : ℝ) := s • G (s*x)
def scaled (s : ℝ) (A : ℝ → Op ι) (x : ℝ) := A (s*x)

theorem Path.scaled (ha : Path G A B) (s : ℝ) :
    Path (rescale s G) (Thermal.scaled s A) (Thermal.scaled s B) := by
  refine ⟨by rw [Thermal.scaled,mul_zero,ha.initial],by rw [Thermal.scaled,mul_zero,ha.back],
    fun _ => ha.ab _,fun _ => ha.ba _,fun u => ?_,fun u => ?_⟩
  · rw [rescale,smul_mul_assoc]
    simpa only [Function.comp_def,mul_one] using!
      (ha.forward (s*u)).scomp u ((hasDerivAt_id' u).const_mul s)
  rw [rescale,← smul_neg, mul_smul_comm]
  simpa only [Function.comp_def,mul_one] using!
    (ha.reverse (s*u)).scomp u ((hasDerivAt_id' u).const_mul s)

theorem carry_scaled (A B : ℝ → Op ι) (s : ℝ) (X : Op ι) :
    carry (scaled s A) (scaled s B) 0 1 X = carry A B 0 s X := by
  simp only [carry,scaled,mul_one,mul_zero]

theorem echo_scaled (K : Op ι) {H : Op ι} (hh : H.IsHermitian) (s : ℝ) (X : Op ι) :
    kick K s (adCalc H cutA X) = carry (scaled s (ratioFlow K H)) (scaled s (ratioFlow H K))
      0 1 (cutIntegral 0 H (kick H s X)) := by
  rw [carry_scaled,echo_identity K hh]

theorem radial_smul (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (q : ℝ) (X : Alg d) (hs : |s| ≤ 1) :
    radial periodic loc z q (s • X) ≤ radial periodic loc z q X := by
  rw [← Complex.coe_smul,radial,shell_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (shell_nonneg _ _ _ _) hs

theorem drive_sum {α : Type} [Fintype α] {K H : Op ι} {W : α → Op ι}
    (h : K-H = ∑ i, W i) (t s : ℝ) :
    rescale s (echoDrive K H) t = ∑ i, s • kick K (s*t) (W i) := by
  simp only [rescale,echoDrive,h,kick,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]

theorem drive_difference {α : Type} [Fintype α] {K H H' : Op ι} {W : α → Op ι}
    (h : H-H' = ∑ i, W i) (t s : ℝ) :
    rescale s (echoDrive K H') t - rescale s (echoDrive K H) t =
      ∑ i, s • kick K (s*t) (W i) := by
  simp only [rescale,echoDrive,kick,← smul_sub,← sub_mul,← mul_sub,
    show K-H'-(K-H) = H-H' by abel,h,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]

end Barrier.Thermal

