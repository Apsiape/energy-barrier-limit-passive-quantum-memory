import Barrier.NestedWidth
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

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

namespace Growth
open Shell.Rate Multi.Estimates
variable {Z u₀ C Y : ℝ} {q l j : ℕ}

theorem ready (μ : Micro) (q : ℕ) (C D : ℝ) (hD : 0 ≤ D) (hc : width μ q ≤ c) :
    ∀ᶠ Y : ℝ in atTop, let w := ⌈c*Real.log Y⌉₊
      ∀ k : ℕ, patchThreshold μ w ≤ k → momentCoeff μ*w ≤ k → (k:ℝ) ≤ D*(w:ℝ)^μ.D →
      ∀ {S : Type} [Fintype S] [DecidableEq S] (R : Finset S), (R.card:ℝ) ≤ C*Y^q → Ready μ R w k := by
  have hc' := (width_pos μ q).trans_le hc
  have ha := (tendsto_pow_atTop (show degree μ q ≠ 0 by unfold degree; omega) (α := ℝ)).eventually
    (data_eventually μ)
  filter_upwards [ha,recovery_scale μ q (μ.D+1) C (logRate μ D) ((le_max_left _ _).trans hc),
    width_limits μ hc',eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,eventually_ge_atTop D]
    with Y h₁ h₂ h₃ hy hC hD'
  intro w k hp hm hk S iS dS R hn
  obtain ⟨hw,hw'⟩ := h₃
  have hu : (w:ℝ) ≤ Y^degree μ q :=
    hw'.trans (le_self_pow₀ hy (by unfold degree; omega))
  have hdata := h₁ w 0 (Nat.cast_nonneg _) hu zero_le_one
  have hR : (R.card:ℝ) ≤ Y^degree μ q := poly_size hy hC (by unfold degree; omega) hn
  have hK : (k:ℝ) ≤ Y^degree μ q := poly_size (l := μ.D) hy hD' (by unfold degree; omega)
    (hk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw' _) hD))
  obtain ⟨b,hb,hl,hs,hb'⟩ := h₂ k hm _ hn
  exact ⟨scale hdata hR hK hw hp (absorb hy hc (Nat.le_ceil _)),
    b,hb,(log_budget hD hk R).trans hl,hs,hb'⟩

end Growth

end Barrier.Nested


