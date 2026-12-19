import Barrier.BlockTest
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

/-- A two-factor entropy test from the same strip argument as the ordered products. -/
theorem two_factor (h : State ρ) (hp : ρ.PosDef) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hn : ∀ t : ℝ, hsSq (flow X (edgePoint t)*flow Y (edgePoint t)) ≤ 1) :
    (trace (ρ * (-QIT.mlog ρ + (X+Y)))).re ≤ 0 := by
  have := h.inhabited
  let F (z : ℂ) := flow (-QIT.mlog ρ) z * (flow X z * flow Y z)
  let g (z : ℂ) := 1 - trace (ρ * F z)
  have hf : StripFlow F (-QIT.mlog ρ + (X+Y)) :=
    (flow_strip (log_herm ρ).neg).mul ((flow_strip hx).mul (flow_strip hy))
  have hd : Differentiable ℂ g :=
    ((trCLM A).differentiable.comp (hf.holo.const_mul ρ)).const_sub _
  have hz : (g 0).re = 0 := by simp [g,hf.origin,h.2]
  have hs : HasDerivAt g (-(trace (ρ * (-QIT.mlog ρ + (X+Y))))) (↑(0:ℝ)) := by
    rw [Complex.ofReal_zero]
    exact ((trCLM A).hasFDerivAt.comp_hasDerivAt _ (hf.slope.const_mul ρ)).const_sub _
  obtain ⟨b,hb⟩ := hf.bound
  have hB (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : -b ≤ (g z).re := by
    rw [show g z = 1 - trace (ρ * F z) from rfl,Complex.sub_re,Complex.one_re]
    linarith [(Complex.re_le_norm _).trans ((h.trace_test _).trans (hb z hz))]
  have hl (z : ℂ) (hz : z.re = 0) : 0 ≤ (g z).re := by
    rw [show g z = 1 - trace (ρ * F z) from rfl,Complex.sub_re,Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans ((h.trace_test _).trans (hf.left z hz)))
  have hr (z : ℂ) (hz : z.re = 1/2) : 0 ≤ (g z).re := by
    obtain ⟨t,rfl⟩ : ∃ t, z = edgePoint t := ⟨z.im,Complex.ext hz rfl⟩
    have he : ρ * flow (-QIT.mlog ρ) (edgePoint t) = (mpow ρ (edgePoint t))ᴴ := by
      rw [flow_neg,mpow_adj,eq_sub_iff_add_eq.mpr (edge_conj t),sub_eq_add_neg,mpow_add,mpow_one hp]
      rfl
    unfold g F
    rw [Complex.sub_re,Complex.one_re,← Matrix.mul_assoc,he]
    let V := flow X (edgePoint t)*flow Y (edgePoint t)
    let U := mpow ρ (edgePoint t)
    have hr := overlap_nonneg (U-V)
    rw [overlap_sub_left,overlap_sub_right,overlap_sub_right,overlap_symm V U] at hr
    change 0 ≤ 1-overlap U V
    have hx' : overlap U U = 1 := mpow_unit h hp _
    have hy' : overlap V V ≤ 1 := hn t
    linarith
  obtain ⟨t,_,ht⟩ := edge_minimum g hd hz hs.real_of_complex hB hl hr
  have := (hr _ (show (edgePoint t).re = 1/2 from rfl)).trans ht
  rwa [Complex.neg_re,neg_nonneg] at this

end Barrier.Nested


