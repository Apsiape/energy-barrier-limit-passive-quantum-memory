import Barrier.FirstRecovery
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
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

variable {I O Z₀ : Finset S}

/-- Both bounds for the same recovery operator, with P the deleted sites,
Z₀ the band, I the first cut neighborhood and O the entrance support. -/
theorem two_norms (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hA : Supported d Z₀ A) (hH : Supported d Z₀ H) (hd : Disjoint P Z₀)
    (hE : E.PosDef) (hW : W.PosDef) (h₁ : Supported d O E) (h₂ : Supported d U W)
    (ho : Disjoint O U) (he : Disjoint P O) (hU : U ⊆ Z₀ ∪ P)
    (hf : AfterCut H U) (hg : AfterCut K Q) (hQ : Supported d Q W)
    (hi : Disjoint I Q) (hp : Disjoint P I)
    (ht : FirstEstimate A H (E*W) P I e u r) (hr : fits (2*u) r)
    (hc : ‖link H W P - link K W P‖ ≤ c ∧ column P (quick H W P - quick K W P) ≤ c) :
    let C := recovery A H W P
    let ρ := bandWeight A (E*W)
    Supported d (Z₀ ∪ P) C ∧ Close (loss (colCost e c r)) (averageOut P (Cᴴ*C)) 1 ∧
      Close (loss (opCost e c r)) (C * averageOut P ρ * Cᴴ) ρ := by
  have : Nonempty (Config d) := config_ne d
  have hY := avg_positive P hW
  have hY' := half_pd (averageOut P W)
  have hW' := half_pd W
  have hs := (hf.end_support h₂ P).1
  obtain ⟨hs',hs''⟩ := hg.end_support hQ P
  refine ⟨recovery_support ha hh (support_mono hA Finset.subset_union_left)
    (support_mono hH Finset.subset_union_left) (support_mono h₂ hU) P,?_,?_⟩
  · apply smooth_gram ha hh hY'.isUnit hW'.isUnit (disjoint_outer hd hH)
      (half_support (avg_support P W)) (half_gram hW P) ht.small hc.2 ht.missing
    intro t h
    obtain ⟨_,_,V,hv,hv',hx⟩ := ht.near t h
    exact ⟨V,hv,disjoint_outer hp hx,hv',support_comm hx hs'' hi⟩
  have h₃ : (E * W).PosDef :=
    (show IsStrictlyPositive (E*W) from ⟨(support_comm h₁ h₂ ho).mul_nonneg
      hE.posSemidef.nonneg hW.posSemidef.nonneg,hE.isUnit.mul hW.isUnit⟩).posDef
  have hj : link H W P ∈ unitary (Alg d) :=
    link_unit (boltz_pd hh _).isUnit hY'.isUnit hW'.isUnit
  have hz := smooth_positive ha hh h₃ (avg_positive P h₃) hj ht.small hc.1 ht.total hr (by
    intro t h
    obtain ⟨h₄,h₅,V,hv,hv',hx⟩ := ht.near t h
    exact ⟨h₄,h₅,V,hv,hv',support_comm hx hs' hi⟩) ht.far
  dsimp only at hz ⊢
  rw [weight_average (disjoint_outer hd hA),average_left (disjoint_outer he h₁)]
  rw [average_left (disjoint_outer he h₁),
    separate_prior hE hW hY h₁ h₂ (avg_inside P h₂) hs ho] at hz
  exact hz

end Visible
end Barrier.Thermal


