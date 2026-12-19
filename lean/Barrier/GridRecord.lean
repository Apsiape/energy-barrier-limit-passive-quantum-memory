import Barrier.LabelRecord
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

open Assembly Assembly.Joined
variable (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem answers_record (Q : G.Answers d periodic loc R) (hρ : State ρ) (t : ℝ)
    (hh : Physical μ L periodic loc H R)
    (a : Register d R A) (b : Register d Rᶜ B) :
    Recorded (ρ.submatrix (reference a b) (reference a b))
      (2 * (rest G loc R).card * (μ.dim:ℝ) + amount t Q ρ) := by
  exact scan_record (labels Q) a b (batch Q) (doubled (edgePower ρ t)) ρ
    (recorded_state Q hρ t) (recorded_live Q hρ t) (assembled Q hρ t hh a b)

theorem grid_record (e : Static.Estimate μ C₀ c₀ h) (hs : 300*width c₀ (2+h) ≤ h)
    (G : Layout μ L h (width c₀ (2+h))) (hh : Physical μ L periodic loc H R)
    (T : Tests d) (hρ : State ρ) {Y ε : ℝ} (he : 0 < ε) (hy : 0 ≤ Y)
    (ht : testSum (exponent μ C₀ c₀ (2+h)) T (μ.β • energy H) ρ R ≤ (L:ℝ)^μ.D * Y)
    (a : Register d R A) (b : Register d Rᶜ B) :
    Recorded (ρ.submatrix (reference a b) (reference a b))
      (2 * (rest G loc R).card * (μ.dim:ℝ) + (L:ℝ)^μ.D * (estimate μ C₀ c₀ h Y + ε)) := by
  obtain ⟨t,_,Q,hq⟩ := common_records e hs G hh T hρ he hy ht
  exact (answers_record Q hρ t hh a b).mono (add_le_add le_rfl hq)

end Layout

end Barrier.Grid


