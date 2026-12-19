import Barrier.LevelCuts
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

/-- The inner edge is the exit toward the deleted sites, the outer
edge is the entrance from the exterior. -/
def edges (h : Interaction d) (ℓ : S → ℕ) (g : ℕ) :=
  crossing h ℓ (100*g) ∪ crossing h ℓ (200*g)

def walls (h : Interaction d) (ℓ : S → ℕ) (g : ℕ) :=
  (crossing h ℓ (96*g) ∪ crossing h ℓ (104*g)) ∪
    (crossing h ℓ (196*g) ∪ crossing h ℓ (204*g))

def levels (g : ℕ) : Finset ℕ :=
  {96*g,100*g,104*g,132*g,168*g,196*g,200*g,204*g}

def allCuts (h : Interaction d) (ℓ : S → ℕ) (g : ℕ) :=
  (levels g).biUnion (crossing h ℓ)

theorem edge_subset : edges h ℓ g ∪ walls h ℓ g ⊆ allCuts h ℓ g := by
  intro i hi
  simp only [edges,walls,Finset.mem_union] at hi
  rcases hi with (he|he)|((he|he)|(he|he))
  all_goals
    refine Finset.mem_biUnion.mpr ⟨_,?_,he⟩
    simp [levels]

theorem edges_live (hi : i ∈ edges h ℓ g) : (h.supp i).Nonempty :=
  (Finset.mem_union.mp hi).elim crossing_nonempty crossing_nonempty

theorem edge_window (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hi : i ∈ edges h ℓ g) (hx : x ∈ h.supp i) :
    Window (100*g) g (ℓ x) ∨ Window (200*g) g (ℓ x) :=
  (Finset.mem_union.mp hi).imp (fun h => hl.wide hh hg h hx) (fun h => hl.wide hh hg h hx)

theorem wall_window (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hi : i ∈ walls h ℓ g) (hx : x ∈ h.supp i) :
    (Window (96*g) g (ℓ x) ∨ Window (104*g) g (ℓ x)) ∨
      (Window (196*g) g (ℓ x) ∨ Window (204*g) g (ℓ x)) := by
  simp only [walls,Finset.mem_union] at hi
  exact hi.imp (Or.imp (fun h => hl.wide hh hg h hx) (fun h => hl.wide hh hg h hx))
    (Or.imp (fun h => hl.wide hh hg h hx) (fun h => hl.wide hh hg h hx))

theorem partition_apart (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) : Apart periodic loc h (edges h ℓ g) (walls h ℓ g) g := by
  intro i hi k hk x hx y hy
  have ha := edge_window hl hh hg hi hx
  have hb := wall_window hl hh hg hk hy
  apply hl.separated (hh.live i hx) (hh.live k hy)
  unfold Window at ha hb
  omega

theorem partition_disjoint (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) : Disjoint (edges h ℓ g) (walls h ℓ g) := by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  obtain ⟨x,hx⟩ := edges_live hi
  obtain ⟨u,hu⟩ := partition_apart hl hh hg i hi i hk x hx x hx
  simp [distAxis,cycleDist] at hu
  exact (Nat.cast_nonneg g).not_gt hu

end Band
end Barrier.Thermal


