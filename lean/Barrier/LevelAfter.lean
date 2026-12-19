import Barrier.LevelWave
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

variable {ℓ : S → ℕ} {g a₀ a₁ a₂ : ℕ} {x y : S} {i : Fin h.count}

theorem after_below (hh : Physical μ L periodic loc h R)
    (I : Finset (Fin h.count)) (a : ℕ) (β : ℝ) :
    AfterCut (total h β (I \ crossing h ℓ a)) (below R ℓ a) := by
  let D := I \ crossing h ℓ a
  let P := below R ℓ a
  have he : Contained h (D \ part h D P) Pᶜ := by
    apply part_other
    intro i hi
    rcases same_side (Finset.mem_sdiff.mp hi).2 with hl|hr
    · exact Or.inl fun x hx => mem_below.mpr ⟨hh.live i hx,hl x hx⟩
    exact Or.inr fun x hx => Finset.mem_compl.mpr fun hz => (hr x hx).not_ge (mem_below.mp hz).2
  refine ⟨_,total h β (part h D P),total_herm h β (D \ part h D P),he.support β,part_inside.support β,?_⟩
  exact (part_pair h D P β).trans (add_comm _ _)

theorem both_after (hh : Physical μ L periodic loc h R) (g : ℕ) (β : ℝ) :
    AfterCut (total h β (firstList h R ℓ g)) (below R ℓ (168*g)) ∧
    AfterCut (total h β (secondList h R ℓ g)) (below R ℓ (132*g)) :=
  ⟨after_below hh _ _ _,after_below hh _ _ _⟩

theorem first_in : Contained h (firstList h R ℓ g) (belt R ℓ g) :=
  middle_in.mono Finset.sdiff_subset (Finset.Subset.refl _)

theorem second_in : Contained h (secondList h R ℓ g) (belt R ℓ g) :=
  first_in.mono Finset.sdiff_subset (Finset.Subset.refl _)

end Band
end Barrier.Thermal


