import Barrier.BandInterfaces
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

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}

variable {C : Finset S}

theorem wave_cut (hh : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hi : Contained h I P) (hf : F ⊆ I) (a : Front B periodic loc h F lines)
    (hc : ∀ i ∈ F, ∀ n : ℕ, (n:ℝ) < j →
      balls periodic loc P (h.supp i) n ⊆ C ∧ Disjoint U (balls periodic loc P (h.supp i) n)) :
    ∃ g : Interaction d, μ.β • energy g = total h μ.β I ∧
      WaveCut B periodic loc P C U j g (total h μ.β (I \ F))
        (terms h μ.β F) (sets h F) a.point := by
  obtain ⟨g,hg,he⟩ := sublist hh hp hi
  refine ⟨g,he,hg,total_herm _ _ _,?_,fun i =>
    ⟨hi i (hf i.property),a.live i i.property,(hh.bounds.toBounded.2 i).1,
      supported_scale (h.localTerm i) _,a.radius hh i⟩,fun i => hc i i.property⟩
  rw [he,total_diff μ.β hf,sub_sub_cancel,terms_eq]

theorem tube (h₁ : Contained h I P) (h₂ : Contained h D P) (h₃ : Contained h F Pᶜ)
    (he : G = I ∪ F) (hd : Disjoint I F) (β : ℝ) :
    Tube P (total h β G) (total h β I) (total h β D) := by
  refine ⟨total_herm _ _ _,total_herm _ _ _,h₁.support _,h₂.support _,?_⟩
  rw [he,total_union β hd,add_sub_cancel_left]
  exact h₃.support _

end Band
end Barrier.Thermal


