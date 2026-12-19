import Barrier.ShellMarginal
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {Z : Finset S} {n N : ℕ}

def size (μ : Micro) (n : ℕ) := 1+n*(μ.dim:ℝ)

theorem size_nn (μ : Micro) (n : ℕ) : 0 ≤ size μ n := by unfold size; positivity

theorem record_nn (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
    0 ≤ recordSize A B C :=
  add_nonneg zero_le_one (Real.log_natCast_nonneg _)

theorem record_le (hh : Physical μ L periodic loc h R)
    (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A) (b : Register d (gap X Y) B)
    (c : Register d (gap Y Z) C) (hz : Z ⊆ R) (hn : Z.card ≤ n) :
    recordSize A B C ≤ size μ n := by
  let e := ((a.expand b h₁).expand c h₂).naming.trans (Equiv.prodAssoc A B C)
  rw [recordSize,← Fintype.card_congr e]
  exact add_le_add le_rfl ((piece_log μ.dim (fun x hx => hh.dim x (hz hx))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)))

theorem tail_nn (μ : Micro) (n : ℕ) (w : ℝ) : 0 ≤ tail μ n w := by
  have := (markov_pos (uniformBounds μ) (zero_lt_one.trans_le μ.range_ge)).1
  unfold tail
  positivity

theorem tail_mono (μ : Micro) (w : ℝ) (hn : n ≤ N) : tail μ n w ≤ tail μ N w := by
  have := (markov_pos (uniformBounds μ) (zero_lt_one.trans_le μ.range_ge)).1
  simp only [tail]
  gcongr

theorem noise_mono (μ : Micro) (w : ℝ) (hn : n ≤ N) (hu : 0 ≤ u) :
    noise μ n w u ≤ noise μ N w u := by
  unfold noise
  exact add_le_add (tail_mono _ _ hn) (by gcongr)

theorem info_nn (hρ : State ρ) (h : X ⊆ Y) : 0 ≤ info ρ h :=
  (hρ.relabel (cut d h)).cmi_nonneg

theorem Comparison.nonneg (g : Comparison periodic loc R P w m h ρ σ) (hρ : State ρ) :
    0 ≤ cost periodic loc R P w m h ρ :=
  (variation_nonneg hρ g.state).trans g.distance

def sepConstant := Classical.choose two_cut_bound

theorem sepConstant_pos : 0 < sepConstant := (Classical.choose_spec two_cut_bound).1

end Barrier.Shell


