import Barrier.GridPower
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

open Register RingRecord DoubleCut
variable {ρ : Alg d} {C₀ c₀ : ℝ}

def band (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block)
    (i : ℕ) := zone periodic loc R (body loc R a) w i

def border (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block)
    (i j : ℕ) := gap (band periodic loc R a i) (band periodic loc R a j)

section
variable (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block)

theorem nest : Five (body loc R a) (band periodic loc R a) :=
  chains periodic loc R w (area a)

theorem last : band periodic loc R a 8 ⊆ buffer periodic loc R a :=
  zone_mono (Nat.cast_nonneg _) (by decide)

def outerRegister (d : Sites S) :=
  (basic d (border periodic loc R a 8 10)).extend (basic d (buffer periodic loc R a)ᶜ)
    (last periodic loc R a)

def innerRegister (d : Sites S) :=
  core (nest periodic loc R a).first (nest periodic loc R a).second
    (basic d (body loc R a)) (basic d _) (basic d _)

/-- The first three rings, the extra annulus out to 10w and the far exterior. -/
def view (ρ : Alg d) :=
  Shell.live (nest periodic loc R a) (basic d _) (basic d _) (basic d _)
    (basic d _) (basic d _) (basic d _) (outerRegister periodic loc R a d) ρ

theorem view_state (hρ : State ρ) : State (view periodic loc R a ρ) := by
  unfold view Shell.live rings
  exact Register.state _ _ hρ

theorem record_weight (hh : Physical μ L periodic loc H R) :
    recordSize (Piece d (body loc R a) ×
      Piece d (gap (body loc R a) (band periodic loc R a 1)) × Piece d (border periodic loc R a 1 2))
      (Piece d (border periodic loc R a 2 4)) (Piece d (border periodic loc R a 4 6)) ≤
      weight periodic loc R a := by
  apply record_le hh (nest periodic loc R a).third (nest periodic loc R a).fourth
    (innerRegister periodic loc R a d) (basic d _) (basic d _) zone_sub
  exact Finset.card_le_card (zone_mono (Nat.cast_nonneg _) (by decide))

end

end Layout

end Barrier.Grid


