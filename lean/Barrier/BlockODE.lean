import Barrier.BlockRadius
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

variable {f G : ℂ → Alg d} {z : ℂ}

theorem disk_move (hr : 0 ≤ r) (hf : Differentiable ℂ f) (hb : 0 ≤ b)
    (hd : ∀ z, ‖z‖ ≤ r → ProductBound (deriv f z) b) (hz : ‖z‖ ≤ r) :
    ProductBound (f z - f 0) (b*r) := by
  intro φ c hc hφ
  have he (u : ℂ) : HasDerivAt (fun u => φ (f u)) (φ (deriv f u)) u :=
    φ.hasFDerivAt.comp_hasDerivAt u (hf u).hasDerivAt
  have hm : ∀ u ∈ Metric.closedBall (0:ℂ) r, ‖deriv (fun u => φ (f u)) u‖ ≤ b*c := by
    intro u hu
    rw [(he u).deriv]
    exact hd u (by simpa [Metric.mem_closedBall] using hu) φ c hc hφ
  have hx := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (he u).differentiableAt) hm (Metric.mem_closedBall_self hr)
      (by simpa [Metric.mem_closedBall] using hz : z ∈ Metric.closedBall (0:ℂ) r)
  rw [map_sub,mul_right_comm]
  rw [sub_zero] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hb hc))

theorem disk_stability (hr : 0 ≤ r) (hf : Differentiable ℂ f) (h₀ : f 0 = 1)
    (hb : 0 ≤ b) (hs : b*r ≤ 1/2)
    (hd : ∀ M, M ∈ caps f r → ∀ z, ‖z‖ ≤ r → ProductBound (deriv f z) (b*M))
    (hz : ‖z‖ ≤ r) :
    ProductBound (f z - 1) (2*b*r) ∧ ProductBound (deriv f z) (2*b) := by
  obtain ⟨M,hM,hmin⟩ := caps_min hr hf.continuous
  have hp := (hM 0 (by simpa)).nn
  have h (u : ℂ) (hu : ‖u‖ ≤ r) : ProductBound (f u - 1) (b*M*r) := by
    rw [← h₀]
    exact disk_move hr hf (mul_nonneg hb hp) (hd M hM) hu
  have hm : M ≤ b*M*r+1 := by
    apply hmin
    intro u hu
    simpa using (h u hu).add (bound_one d)
  have hk : M ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hs hp]
  have he : b*M ≤ 2*b := by rw [mul_comm 2]; gcongr
  exact ⟨(h z hz).increase (mul_le_mul_of_nonneg_right he hr),(hd M hM z hz).increase he⟩

end Barrier.Block


