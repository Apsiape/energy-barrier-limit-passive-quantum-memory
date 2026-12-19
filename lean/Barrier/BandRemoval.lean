import Barrier.RemovalMap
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

open Example
variable {C ρ : Alg d} {δ ε : ℝ}

variable {I O Z₀ J₀ : Finset S} {p s : ℝ}

theorem band_removal (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hA : Supported d Z₀ A) (hH : Supported d Z₀ H) (hd : Disjoint P Z₀)
    (hE : E.PosDef) (hW : W.PosDef) (h₁ : Supported d O E) (h₂ : Supported d U W)
    (ho : Disjoint O U) (he : Disjoint P O) (hU : U ⊆ Z₀ ∪ P)
    (hf : AfterCut H U) (hg : AfterCut K Q) (hQ : Supported d Q W)
    (hi : Disjoint I Q) (hp : Disjoint P I)
    (ht : FirstEstimate A H (E*W) P I e u r) (hr : fits (2*u) r)
    (hc : ‖link H W P - link K W P‖ ≤ c ∧ column P (quick H W P - quick K W P) ≤ c)
    (hj : J₀ ⊆ P) (hz : Z₀ ∪ P ⊆ R)
    (hv : V ∈ unitary (Alg d)) (hv' : Supported d R V) (hm : Supported d J₀ᶜ V)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hsp : s*p=1) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hl : ε ≤ 1/2) (hcol : loss (colCost e c r) ≤ ε)
    (hop : loss (opCost e c r) ≤ ε)
    (hwt : let σ := V * bandWeight A (E*W) * Vᴴ
           ∀ M, sn p (M * positivePower σ s) ≤ (1+6*δ)*sn p (M * boltz s D) ∧
             sn p (M * boltz s D) ≤ (1+6*δ)*sn p (M * positivePower σ s)) :
    ∃ Λ, Removes J₀ R p s D (removalCost δ ε) Λ := by
  have : Nonempty (Config d) := config_ne d
  have h₃ : (E * W).PosDef :=
    (show IsStrictlyPositive (E*W) from ⟨(support_comm h₁ h₂ ho).mul_nonneg
      hE.posSemidef.nonneg hW.posSemidef.nonneg,hE.isUnit.mul hW.isUnit⟩).posDef
  have hρ : (bandWeight A (E*W)).PosDef := by
    rw [weight_factor ha h₃]
    exact gram_strict (dressed_unit ha (half_pd _).isUnit)
  have hp' : 1 < p := by nlinarith
  obtain ⟨h₄,h₅,h₆⟩ := two_norms ha hh hA hH hd hE hW h₁ h₂ ho he hU hf hg hQ hi hp ht hr hc
  exact ⟨_,removal_map hρ hp' hs hs' hsp hε hl (h₅.enlarge zero_le_one hcol)
    (h₆.enlarge hρ.posSemidef.nonneg hop) hj (Finset.subset_union_right.trans hz)
    (support_mono h₄ hz) hv hv' hm hδ hwt⟩

end Visible
end Barrier.Thermal


