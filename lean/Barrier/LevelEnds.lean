import Barrier.LevelEstimates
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

def exitWeight (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (β : ℝ) :=
  omega (total h β (rightSide h R ℓ g)) (tubeBase h β ℓ g (innerTube R ℓ g))
    (total h β (crossing h ℓ (100*g)))

def entranceWeight (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (β : ℝ) :=
  omega (total h β (leftSide h R ℓ g)) (tubeBase h β ℓ g (outerTube R ℓ g))
    (total h β (crossing h ℓ (200*g)))

theorem exit_support (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) : Supported d (innerEnd R ℓ g) (exitWeight h R ℓ g β) :=
  (both_tubes hl hh hg β).1.omega_support ((right_in hh).support β)

theorem entrance_support (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) : Supported d (outerEnd R ℓ g) (entranceWeight h R ℓ g β) :=
  (both_tubes hl hh hg β).2.omega_support (left_in.support β)

theorem together (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) :
    omega (total h β (leftSide h R ℓ g) + total h β (rightSide h R ℓ g))
      (total h β (isolated h ℓ g)) (total h β (edges h ℓ g)) =
        entranceWeight h R ℓ g β * exitWeight h R ℓ g β := by
  obtain ⟨ha,hb⟩ := both_tubes hl hh hg β
  rw [cuts_split hl hh hg]
  exact ends_product (total_herm _ _ _) hb ha (left_in.support β) ((right_in hh).support β)
    ends_disjoint

theorem disjoint_iso : Disjoint (isolated h ℓ g) (edges h ℓ g) :=
  disjoint_compl_left.mono_right Finset.subset_union_left

theorem both_visible (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hD : μ.D = 2)
    (hu : (edges h ℓ g).card * B.J ≤ q) :
    OnBand B periodic loc (belt R ℓ g) q
      (entranceWeight h R ℓ g μ.β * exitWeight h R ℓ g μ.β) ∧
    OnBand B periodic loc (belt R ℓ g) q (exitWeight h R ℓ g μ.β) := by
  have he := (a.front hl hh).mono (Finset.subset_union_left.trans edge_subset)
  have hv : Supported d (belt R ℓ g)ᶜ
      (total h μ.β (leftSide h R ℓ g) + total h μ.β (rightSide h R ℓ g)) :=
    disjoint_outer belt_disjoint (support_add
      (support_mono (left_in.support _) Finset.subset_union_left)
      (support_mono ((right_in hh).support _) Finset.subset_union_right))
  constructor
  · rw [← together hl hh hg]
    exact he.visible hh hD (Finset.Subset.refl _) (fun i _ => hh.live i)
      (fun i _ => hh.live i) disjoint_iso hv hu
  have hx : Disjoint (part h (isolated h ℓ g) (innerTube R ℓ g)) (crossing h ℓ (100*g)) :=
    disjoint_iso.mono part_subset Finset.subset_union_left
  exact (he.mono Finset.subset_union_left).visible hh hD (Finset.Subset.refl _)
    (fun i _ => hh.live i) (fun i _ => hh.live i) hx
    (disjoint_outer exit_away.symm ((right_in hh).support _))
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left))
      B.nonneg).trans hu)

end Band
end Barrier.Thermal


