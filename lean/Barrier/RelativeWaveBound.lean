import Barrier.VisibleSlope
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




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

theorem interval_gap [Nonempty ι] (ha : A 0 = 1)
    (hd : ∀ u, HasDerivAt A (G u * A u) u)
    (hc : 0 ≤ C) (hs : |t| *C ≤ 1/2)
    (hb : ∀ u, |u| ≤ |t| → ‖G u‖ ≤ C) :
    ‖A t - 1‖ ≤ 2*(|t| *C) := by
  let v := fun x : ℝ => (1-x)*t
  have hf (x : ℝ) : HasDerivAt (A ∘ v)
      (((-t) • G (v x)) * (A ∘ v) x) x := by
    have hh : HasDerivAt v (-t) x := by
      simpa [v] using ((hasDerivAt_id' x).const_sub 1).mul_const t
    rw [smul_mul_assoc]
    exact (hd _).scomp x hh
  have hz : (A ∘ v) 1 = 1 := by simp [v,ha]
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖(-t) • G (v x)‖ ≤ |t| *C := by
    have hv : |v x| ≤ |t| := by
      rw [show v x = (1-x)*t from rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hx.1])
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (hb _ hv) (abs_nonneg _)
  simpa [v] using small_gap hz hf (by positivity) hs he

theorem relative_compare [Nonempty ι] (ha : A 0 = 1) (ha' : A' 0 = 1)
    (hd : ∀ u, HasDerivAt A (G u * A u) u) (hd' : ∀ u, HasDerivAt A' (G' u * A' u) u)
    (hu : ∀ u, A u ∈ unitary (Op ι)) (hg : ∀ u, (G u)ᴴ = -G u)
    (hc : 0 ≤ C) (hs : |t| *C ≤ 1/2)
    (hb : ∀ u, |u| ≤ |t| → ‖G' u - G u‖ ≤ C) :
    ‖A' t - A t‖ ≤ 2*(|t| *C) := by
  let D := fun u => (A u)ᴴ * (G' u - G u) * A u
  have hi (u : ℝ) : A u * (A u)ᴴ = 1 := (hu u).2
  have hf (u : ℝ) : HasDerivAt (fun v => (A v)ᴴ * A' v)
      (D u * ((A u)ᴴ * A' u)) u := by
    convert! (hd u).star.mul (hd' u) using 1
    simp only [D,Matrix.star_eq_conjTranspose,conjTranspose_mul,hg]
    rw [mul_assoc _ (A u),← mul_assoc (A u),hi,one_mul]
    noncomm_ring
  have he (u : ℝ) (hv : |u| ≤ |t|) : ‖D u‖ ≤ C := by
    have hx := (CStarRing.norm_of_mem_unitary (hu u)).le
    exact (quad_bound _ _ _ ((Matrix.l2_opNorm_conjTranspose _).le.trans hx) (hb u hv) hx).trans_eq
      (by ring)
  have h₀ : (A 0)ᴴ * A' 0 = 1 := by rw [ha,ha',conjTranspose_one,one_mul]
  have hh := interval_gap (A := fun v => (A v)ᴴ * A' v) h₀ hf hc hs he
  have hx := norm_mul_le (A t) ((A t)ᴴ * A' t - 1)
  rw [mul_sub,← mul_assoc,hi,one_mul,mul_one,CStarRing.norm_of_mem_unitary (hu t),one_mul] at hx
  exact hx.trans hh

end Visible
end Barrier.Thermal

