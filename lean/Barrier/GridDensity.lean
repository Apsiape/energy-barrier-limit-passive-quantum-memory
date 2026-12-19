import Barrier.GridRecord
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

def borderFee (μ : Micro) (L h w : ℕ) : ℝ :=
  if h < L then 2 * μ.dim * μ.occupancy * ((μ.D:ℝ)^2 * (300*w:ℝ)^2) / (h:ℝ)^2 else 0

theorem border_le (G : Layout μ L h w) (hh : Physical μ L periodic loc H R) (hp : 0 < h) :
    2 * (rest G loc R).card * (μ.dim:ℝ) ≤ (L:ℝ)^μ.D * borderFee μ L h w := by
  have hr := G.reserve_count hh
  unfold borderFee
  split_ifs at hr ⊢ with hL
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hc : ((rest G loc R).card:ℝ) * h^2 ≤
        μ.occupancy * ((μ.D:ℝ)^2 * (300*w:ℝ)^2 * (L:ℝ)^μ.D) := by exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2 * μ.dim)]
  · have he := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hr)).resolve_right
      (pow_ne_zero _ hp.ne')
    simp [he]

def density (μ : Micro) (L h : ℕ) (C₀ c₀ Y ε : ℝ) :=
  borderFee μ L h (width c₀ (2+h)) + (estimate μ C₀ c₀ h Y + ε)

theorem density_bound (e : Static.Estimate μ C₀ c₀ h)
    (hw : 0 < width c₀ (2+h)) (hs : 300*width c₀ (2+h) ≤ h)
    (hh : Physical μ L periodic loc H R) (T : Tests d) (hρ : State ρ)
    {Y ε : ℝ} (he : 0 < ε) (hy : 0 ≤ Y)
    (ht : testSum (exponent μ C₀ c₀ (2+h)) T (μ.β • energy H) ρ R ≤ (L:ℝ)^μ.D * Y)
    (a : Register d R A) (b : Register d Rᶜ B) :
    Recorded (ρ.submatrix (reference a b) (reference a b))
      ((L:ℝ)^μ.D * density μ L h C₀ c₀ Y ε) := by
  obtain ⟨G⟩ := Grid.partition μ L hw hs
  apply (grid_record e hs G hh T hρ he hy ht a b).mono
  rw [density,mul_add _ (borderFee _ _ _ _)]
  exact add_le_add (G.border_le hh (by omega)) le_rfl

end Layout

end Barrier.Grid


