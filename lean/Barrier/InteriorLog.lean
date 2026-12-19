import Barrier.AlignNorm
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

variable {I₀ : Finset S}

set_option maxHeartbeats 550000 in
theorem spatial_log {R : Finset S} (hl : Physical μ n periodic loc h R) (hu : P ⊆ U)
    (hw : μ.r ≤ t) (hr : |s| ≤ s₀ (uniformBounds μ)) (hs : |s| ≤ 1)
    (ht : (2*t+1) * |s| * adCost (uniformBounds μ) * 4 ≤ 1/2)
    (hv : 4*ballScale μ t * |s| ≤ v)
    (hI : I₀ ⊆ R) (hQ : Q ⊆ R)
    (hi : region periodic loc I₀ t ∩ R ⊆ P) (hq : region periodic loc Q μ.r ∩ R ⊆ I₀)
    {B Y : Alg d} (hy : Supported d Pᶜ Y) (hb : B.PosDef)
    (hg : B = boltz s (centered h μ.β U) * Y * boltz s (centered h μ.β U))
    (hlog : ‖QIT.mlog B‖ ≤ t + 8*regionSize (uniformBounds μ) U + 1)
    (ha : avgCost μ I₀ U t v ≤ 1/2) :
    ∃ Z : Alg d, Supported d Qᶜ Z ∧ Z.IsHermitian ∧
      ‖QIT.mlog B - (-((2*s) • centered h μ.β U) + Z)‖ ≤
        4*avgCost μ I₀ U t v*(1+10*(t+8*regionSize (uniformBounds μ) U+1)) := by
  let K (R : Finset S) := (2*s) • centered h μ.β R
  have hk (R : Finset S) : (K R).IsHermitian :=
    (centered_herm _ _ _).smul (by simp [IsSelfAdjoint])
  have hw' := zero_le_one.trans (μ.range_ge.trans hw)
  have hi' := ((clip_contains periodic loc hI hw').trans hi).trans hu
  have hq' := (clip_contains periodic loc hQ (zero_le_one.trans μ.range_ge)).trans hq
  have he := omitted_support hl (hq.trans hi')
  have hj : Supported d Qᶜ (K U - K I₀) := by
    have hd := support_scalar (supported_sub he (omitted_support hl hq)) (2*s)
    rwa [sub_sub_sub_cancel_right,smul_sub] at hd
  have hc : Supported d I₀ (K U - (K U-K I₀)) := by
    rw [sub_sub_cancel]
    exact support_scalar (centered_support _ _ _) _
  have hb' : 0 ≤ regionSize (uniformBounds μ) U := regionSize_nonneg _ _
  have hk' : ‖K U‖ ≤ 2*regionSize (uniformBounds μ) U :=
    region_centered_bound (b := uniformBounds μ) (n := (wide μ d).dim) hl.bounds.toBounded (Finset.Subset.refl _) hs
  have hi'' : ‖K I₀‖ ≤ 2*regionSize (uniformBounds μ) U :=
    region_centered_bound (b := uniformBounds μ) (n := (wide μ d).dim) hl.bounds.toBounded hi' hs
  have hlog' : ‖-CFC.log B - (0:Alg d)‖ ≤ t + 8*regionSize (uniformBounds μ) U + 1 := by
    rw [sub_zero,norm_neg]
    exact hlog
  exact align_log hq' (hk U) ((hk U).sub (hk I₀)) hj hc hlog
    (by linarith) ((norm_sub_le _ _).trans (by linarith))
    (spatial_average hl hu hw hr hs ht hv hI hi hy (zero_support _ _) hb.isStrictlyPositive hg hlog') ha

end Barrier.Nested


