import Barrier.MultiMix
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

def Controls (ρ : Op A) (f : ℝ → Op A) (a b c : ℝ) :=
  ∃ T, (0:Op A) ≤ T ∧ (trace T).re ≤ c ∧ ∀ t ∈ Icc a b, sqr ρ (f t) ≤ T

theorem control (h : State ρ) (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (ht : a ≤ b) (hb : ∀ t ∈ Icc a b, ‖f t‖ ≤ u ∧ ‖g t‖ ≤ v) :
    Controls ρ f a b (u^2+(b-a)*(u^2+v^2)) :=
  ⟨_,area_nn h ht f g,area_trace h (continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt) hg ht hb,fun _ ht => area_ge h hd hg ht⟩

theorem Controls.mono (hf : Controls ρ f a b c) (h : c ≤ r) :
    Controls ρ f a b r := by
  obtain ⟨T,ht,hc,he⟩ := hf
  exact ⟨T,ht,hc.trans h,he⟩

theorem dominate (h : State σ) (hf : Controls ρ f a b u) (hg : Controls ρ g a b v)
    (hp : 0 < p) (hq : 0 < q) (hs : p*u + q*v ≤ c) (hc : c ≤ 1/2) :
    ∃ T, Cover σ T c ∧
      ∀ t ∈ Icc a b, sqr ρ (f t) ≤ p⁻¹ • T ∧ sqr ρ (g t) ≤ q⁻¹ • T := by
  obtain ⟨X,hx,hu,he⟩ := hf
  obtain ⟨Y,hy,hv,hd⟩ := hg
  let W := p • X + q • Y
  have h₁ := smul_nonneg hp.le hx
  have h₂ := smul_nonneg hq.le hy
  have hw : 0 ≤ W := add_nonneg h₁ h₂
  have ht : (trace W).re ≤ c := by
    unfold W
    rw [trace_add,Complex.add_re,trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hp.le)
      (mul_le_mul_of_nonneg_left hv hq.le)).trans hs
  have hh := blend_ge h (T := W) (by linarith)
  refine ⟨_,blend_cover h hw ht hc,fun t h' => ⟨?_,?_⟩⟩
  · have hX := smul_le_smul_of_nonneg_left
      (show p • X ≤ blend σ W from (le_add_of_nonneg_right h₂).trans hh) (inv_pos.mpr hp).le
    rw [inv_smul_smul₀ hp.ne'] at hX
    exact (he t h').trans hX
  · have hY := smul_le_smul_of_nonneg_left
      (show q • Y ≤ blend σ W from (le_add_of_nonneg_left h₁).trans hh) (inv_pos.mpr hq).le
    rw [inv_smul_smul₀ hq.ne'] at hY
    exact (hd t h').trans hY

end Barrier.Multi


