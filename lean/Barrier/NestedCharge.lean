import Barrier.NestedBlock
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

theorem charge (a : Data μ w Z u₀) (hf : (F.card:ℝ) ≤ Z) (hr : (R.card:ℝ) ≤ Z)
    (hk : (k:ℝ) ≤ Z) :
    Bound Z u₀ 33 1 (k * Real.exp (-(w:ℝ)) + 2 * drift μ F R w k) := by
  have h₁ := a.num (x := 1) (by norm_num) (by norm_num)
  have h₂ := a.num (x := 2) (by norm_num) (by norm_num)
  have h₄ := a.num (x := 4) (by norm_num) (by norm_num)
  have h₁₀ := a.num (x := 10) (by norm_num) (by norm_num)
  have hm : Bound Z u₀ 0 1 (Real.exp (-(w:ℝ))) := by
    have hr' : Shell.Rate.rate μ ≤ 1 :=
      (min_le_left _ _).trans (by linarith [decay_le_one μ])
    simpa using a.spatial hr'
  have hd := (a.card hk).mul ((h₄.mul (a.average hf hr)).mul
    (h₁.add (h₁₀.mul (a.radius hr))))
  simpa [drift,margin] using ((a.card hk).mul hm).add (h₂.mul hd)

theorem scale (a : Data μ w Z u₀) (hr : (R.card:ℝ) ≤ Z)
    (hk : (k:ℝ) ≤ Z) (hw : μ.r ≤ w) (hp : patchThreshold μ w ≤ k)
    (he : Z^40*u₀ ≤ 1) (F : Finset S) (hF : F ⊆ R) : Nested.Scale μ F R w k := by
  have hf := (Nat.cast_le.mpr (Finset.card_le_card hF)).trans hr
  have hc := patch_conditions μ (μ.range_ge.trans hw) hp
  obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := hc
  have hs : |1/(2*(k:ℝ))| = 1/(2*(k:ℝ)) := abs_of_pos (by positivity)
  rw [hs] at h₂ h₃ h₄
  refine ⟨hw,by exact_mod_cast h₁,h₂,h₃,h₄,?_,?_⟩
  · have h := (a.num (x := 2) (by norm_num) (by norm_num)).mul (a.average hf hr)
    have ht := (h.relax (l := 40) (β := 1) (by decide) (by norm_num)).le
    rw [Real.rpow_one] at ht
    linarith only [ht.trans he]
  have ht := ((charge a hf hr hk).relax (l := 40) (by decide) le_rfl).le
  rw [Real.rpow_one] at ht
  exact ht.trans he

end Growth

end Barrier.Nested


