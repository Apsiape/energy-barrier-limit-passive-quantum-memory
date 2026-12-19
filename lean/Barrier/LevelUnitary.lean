import Barrier.LevelEnds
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

def changeUnitary (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (β : ℝ) :=
  leftFlow (genA (tubeBase h β ℓ g (outerTube R ℓ g)) (total h β (crossing h ℓ (200*g)))) 1 *
  leftFlow (genA (tubeBase h β ℓ g (innerTube R ℓ g)) (total h β (crossing h ℓ (100*g)))) 1

theorem change_unit (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (β : ℝ) :
    changeUnitary h R ℓ g β ∈ unitary (Alg d) :=
  Submonoid.mul_mem _ (cut_unitary (total_herm _ _ _) (total_herm _ _ _) _)
    (cut_unitary (total_herm _ _ _) (total_herm _ _ _) _)

theorem change_support (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) :
    Supported d (outerTube R ℓ g ∪ innerTube R ℓ g) (changeUnitary h R ℓ g β) := by
  obtain ⟨ha,hb⟩ := both_tubes hl hh hg β
  exact support_prod (support_mono (hb.unitary_support _) Finset.subset_union_left)
    (support_mono (ha.unitary_support _) Finset.subset_union_right)

theorem change_weight (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) :
    let V := changeUnitary h R ℓ g β
    let W := entranceWeight h R ℓ g β * exitWeight h R ℓ g β
    Layout.modifiedWeight (total h β (edges h ℓ g)ᶜ) (total h β (isolated h ℓ g))
      (total h β (edges h ℓ g)) = V * bandWeight (total h β (middle h R ℓ g)) W * Vᴴ := by
  obtain ⟨ha,hb⟩ := both_tubes hl hh hg β
  rw [edges_split h R,cuts_split hl hh hg]
  exact tube_weight (total_herm _ _ _) hb ha (left_in.support β) ((right_in hh).support β)
    (middle_in.support β) (total_herm _ _ _) ends_disjoint belt_disjoint

theorem exit_after :
    innerEnd R ℓ g ⊆ below R ℓ (168*g) ∧ innerEnd R ℓ g ⊆ below R ℓ (132*g) := by
  constructor <;> intro x hx <;>
    simp only [innerEnd,exitZone,innerTube,Finset.mem_union,mem_below,mem_slice] at hx ⊢ <;> grind

theorem first_away :
    Disjoint (firstZone R ℓ g) (below R ℓ (132*g)) ∧
      Disjoint (exitZone R ℓ g) (firstZone R ℓ g) := by
  constructor <;> apply Finset.disjoint_left.mpr <;> intro x hx hy <;>
    simp only [firstZone,exitZone,mem_below,mem_slice] at hx hy <;> omega

end Band
end Barrier.Thermal


