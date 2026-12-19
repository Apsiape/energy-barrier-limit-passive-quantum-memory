import Barrier.LevelCover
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

def below (R : Finset S) (ℓ : S → ℕ) (a : ℕ) := R.filter fun x => ℓ x ≤ a
def above (R : Finset S) (ℓ : S → ℕ) (a : ℕ) := R.filter fun x => a < ℓ x
def slice (R : Finset S) (ℓ : S → ℕ) (a b : ℕ) := R.filter fun x => a < ℓ x ∧ ℓ x ≤ b

@[simp] theorem mem_below : x ∈ below R ℓ a₀ ↔ x ∈ R ∧ ℓ x ≤ a₀ := by simp [below]
@[simp] theorem mem_above : x ∈ above R ℓ a₀ ↔ x ∈ R ∧ a₀ < ℓ x := by simp [above]
@[simp] theorem mem_slice : x ∈ slice R ℓ a₀ a₁ ↔ x ∈ R ∧ a₀ < ℓ x ∧ ℓ x ≤ a₁ := by simp [slice]

abbrev exitZone (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := below R ℓ (100*g)
abbrev entrance (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := above R ℓ (200*g)
abbrev belt (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := slice R ℓ (100*g) (200*g)
abbrev innerTube (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := slice R ℓ (96*g) (104*g)
abbrev outerTube (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := slice R ℓ (196*g) (204*g)
abbrev innerEnd (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := exitZone R ℓ g ∪ innerTube R ℓ g
abbrev outerEnd (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := entrance R ℓ g ∪ outerTube R ℓ g

theorem ends_disjoint : Disjoint (outerEnd R ℓ g) (innerEnd R ℓ g) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [outerEnd,innerEnd,entrance,exitZone,outerTube,innerTube,
    Finset.mem_union,mem_above,mem_below,mem_slice] at hx hy
  omega

theorem belt_disjoint : Disjoint (belt R ℓ g) (entrance R ℓ g ∪ exitZone R ℓ g) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [belt,entrance,exitZone,Finset.mem_union,mem_above,mem_below,mem_slice] at hx hy
  omega

theorem inner_in_belt : innerEnd R ℓ g ⊆ belt R ℓ g ∪ exitZone R ℓ g := by
  intro x hx
  simp only [innerEnd,belt,exitZone,innerTube,Finset.mem_union,mem_below,mem_slice] at hx ⊢
  grind

theorem working_area : (belt R ℓ g ∪ exitZone R ℓ g) ∪ (outerTube R ℓ g ∪ innerTube R ℓ g)
    ⊆ below R ℓ (204*g) := by
  intro x hx
  simp only [belt,exitZone,outerTube,innerTube,Finset.mem_union,mem_below,mem_slice] at hx ⊢
  grind

theorem tubes_away : Disjoint (below R ℓ (96*g)) (outerTube R ℓ g ∪ innerTube R ℓ g) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [outerTube,innerTube,Finset.mem_union,mem_below,mem_slice] at hx hy
  omega

theorem edges_inside (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) :
    Contained h (crossing h ℓ (100*g)) (innerTube R ℓ g) ∧
    Contained h (crossing h ℓ (200*g)) (outerTube R ℓ g) := by
  constructor <;> intro i hi x hx
  all_goals
    have hw := hl.wide hh hg hi hx
    unfold Window at hw
    exact mem_slice.mpr ⟨hh.live i hx,by omega,by omega⟩

theorem edges_disjoint (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) :
    Disjoint (crossing h ℓ (200*g)) (crossing h ℓ (100*g)) := by
  obtain ⟨ha,hb⟩ := edges_inside hl hh hg
  apply Finset.disjoint_left.mpr
  intro i hi hk
  obtain ⟨x,hx⟩ := crossing_nonempty hi
  exact Finset.disjoint_left.mp (ends_disjoint (R := R) (ℓ := ℓ) (g := g))
    (Finset.mem_union_right _ (hb i hi hx)) (Finset.mem_union_right _ (ha i hk hx))

end Band
end Barrier.Thermal


