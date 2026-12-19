import Barrier.Metric
import Barrier.Edge
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Matrix TwoD Set
namespace Barrier

variable {A : Type} [Fintype A] [DecidableEq A]

theorem unit_hs_gap {X Y : Op A} (hx : hsSq X = 1) (hy : hsSq Y = 1) :
    hsSq (X-Y) = 2*(1-overlap X Y) := by
  change overlap X X = 1 at hx
  change overlap Y Y = 1 at hy
  change overlap (X-Y) (X-Y) = _
  rw [overlap_sub_left,overlap_sub_right,overlap_sub_right,overlap_symm Y X,hx,hy]
  ring

/-- Scalar trace conditions for one of the two orders of §4.
X is the faithful joint power on the far edge. Y is the ordered product. -/
structure OrderTrace (X Y : ℝ → Op A) (x : ℝ) (f : ℂ → ℂ) : Prop where
  holo : Differentiable ℂ f
  origin : f 0 = 1
  slope : HasDerivAt f (-(x:ℂ)) 0
  bound : ∃ b : ℝ, ∀ z : ℂ, z.re ∈ Icc (0:ℝ) (1/2) → ‖f z‖ ≤ b
  left : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1
  norm : ∀ t, hsSq (Y t) = 1
  edge : ∀ t, f (edgePoint t) = trace ((X t)ᴴ * Y t)

omit [DecidableEq A] in
theorem OrderTrace.real_slope {X Y : ℝ → Op A} {x : ℝ} {f : ℂ → ℂ}
    (h : OrderTrace X Y x f) :
    HasDerivAt (fun t : ℝ => (f t).re) (-x) 0 := by
  have ht : HasDerivAt f (-(x:ℂ)) (↑(0:ℝ)) := by simpa using h.slope
  simpa using ht.real_of_complex

theorem simultaneous_orders {X Y Z : ℝ → Op A} {x : ℝ} {f g : ℂ → ℂ}
    (h : OrderTrace X Y x f) (k : OrderTrace X Z x g) (hu : ∀ t, hsSq (X t) = 1) :
    ∃ t ∈ Icc (-1:ℝ) 1, hs (X t - Y t) ≤ 2 * Real.sqrt x ∧
      hs (X t - Z t) ≤ 2 * Real.sqrt x := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨c,hc⟩ := k.bound
  have hB (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : (f z).re + (g z).re ≤ b+c :=
    add_le_add ((Complex.re_le_norm _).trans (hb z hz)) ((Complex.re_le_norm _).trans (hc z hz))
  have hl (z : ℂ) (hz : z.re = 0) : (f z).re ≤ 1 ∧ (g z).re ≤ 1 :=
    ⟨(Complex.re_le_norm _).trans (h.left z hz),(Complex.re_le_norm _).trans (k.left z hz)⟩
  obtain ⟨t,ht,hy,hz⟩ := common_parameter f g
    (fun t => hsSq (X t - Y t)) (fun t => hsSq (X t - Z t)) h.holo k.holo
    h.origin k.origin h.real_slope k.real_slope hB hl (by
      intro t
      refine ⟨overlap_nonneg _,overlap_nonneg _,?_,?_⟩
      · rw [h.edge]
        exact unit_hs_gap (hu t) (h.norm t)
      · rw [k.edge]
        exact unit_hs_gap (hu t) (k.norm t))
  have he : Real.sqrt (4*x) = 2*Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  exact ⟨t,ht,(Real.sqrt_le_sqrt hy).trans_eq he,(Real.sqrt_le_sqrt hz).trans_eq he⟩

end Barrier
