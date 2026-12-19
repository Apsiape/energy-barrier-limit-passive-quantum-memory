import Barrier.LevelSplit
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

def middle (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  part h (edges h ℓ g)ᶜ (belt R ℓ g)

def sides (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  (edges h ℓ g)ᶜ \ middle h R ℓ g

def leftSide (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  part h (sides h R ℓ g) (entrance R ℓ g)

def rightSide (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  sides h R ℓ g \ leftSide h R ℓ g

theorem middle_in : Contained h (middle h R ℓ g) (belt R ℓ g) := part_inside

theorem left_in : Contained h (leftSide h R ℓ g) (entrance R ℓ g) := part_inside

theorem right_in (hh : Physical μ L periodic loc h R) :
    Contained h (rightSide h R ℓ g) (exitZone R ℓ g) := by
  apply part_other
  intro i hi
  obtain ⟨he,hz⟩ := Finset.mem_sdiff.mp hi
  have ho := he
  simp only [edges,Finset.mem_compl,Finset.mem_union,not_or] at he
  rcases same_side he.1 with ha|ha
  · exact Or.inr fun x hx => mem_below.mpr ⟨hh.live i hx,ha x hx⟩
  rcases same_side he.2 with hb|hb
  · exact (hz (Finset.mem_filter.mpr ⟨ho,fun x hx =>
      mem_slice.mpr ⟨hh.live i hx,ha x hx,hb x hx⟩⟩)).elim
  exact Or.inl fun x hx => mem_above.mpr ⟨hh.live i hx,hb x hx⟩

theorem edges_split (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (β : ℝ) :
    total h β (edges h ℓ g)ᶜ = total h β (middle h R ℓ g) +
      (total h β (leftSide h R ℓ g) + total h β (rightSide h R ℓ g)) := by
  rw [rightSide,leftSide,← part_pair,sides,middle,← part_pair]

theorem cuts_split (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) :
    total h β (edges h ℓ g) =
      total h β (crossing h ℓ (200*g)) + total h β (crossing h ℓ (100*g)) := by
  rw [edges,Finset.union_comm,total_union β (edges_disjoint hl hh hg)]

end Band
end Barrier.Thermal


