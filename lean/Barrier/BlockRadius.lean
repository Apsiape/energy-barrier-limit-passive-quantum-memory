import Barrier.BlockCompare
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

theorem ProductBound.add (h : ProductBound A u) (g : ProductBound B v) :
    ProductBound (A+B) (u+v) := by
  intro φ c hc hf
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h φ c hc hf) (g φ c hc hf))

theorem bound_global (d : Sites S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Alg d, ProductBound T (C*‖T‖) := by
  let a : Bounds := ⟨Finset.univ.sup d.dim,Fintype.card S + 1,1,1,
    by omega,le_rfl,le_rfl⟩
  have ha : Small a d Finset.univ :=
    ⟨by simp [a],fun x hx => Finset.le_sup (f := d.dim) hx⟩
  exact ⟨multiplier a,(multiplier_pos _).le,fun T =>
    bound_local ha (support_iff_miss.mpr (by simp))⟩

variable {f : ℂ → Alg d} {z : ℂ}

def caps (f : ℂ → Alg d) (r : ℝ) : Set ℝ :=
  {C | ∀ z, ‖z‖ ≤ r → ProductBound (f z) C}

theorem caps_min (hr : 0 ≤ r) (hf : Continuous f) :
    ∃ M, IsLeast (caps f r) M := by
  have he : (caps f r).Nonempty := by
    obtain ⟨C,hC,hb⟩ := bound_global d
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) r).bddAbove_image hf.norm.continuousOn
    refine ⟨C*D,fun z hz => (hb (f z)).increase (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact hD ⟨z,by simpa [Metric.mem_closedBall] using hz,rfl⟩
  have hl : BddBelow (caps f r) :=
    ⟨0,fun _ h => (h 0 (by simpa)).nn⟩
  refine ⟨sInf (caps f r),?_,fun _ h => csInf_le hl h⟩
  intro z hz φ c hc hφ
  rcases hc.eq_or_lt with hc|hc
  · obtain ⟨C,hC⟩ := he
    have h := hC z hz φ c hc.le hφ
    simpa [← hc] using h
  apply (div_le_iff₀ hc).mp
  exact le_csInf he fun _ h => (div_le_iff₀ hc).mpr (h z hz φ c hc.le hφ)

end Barrier.Block


