import Barrier.KickTerms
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


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

theorem radial_cont (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (q : ℝ) : Continuous (radial (d := d) periodic loc z q) := by
  unfold radial shellCost
  simp only [← shell_apply]
  fun_prop

theorem radial_series {W : ℕ → Alg d} (he : HasSum W X)
    (hw : ∀ n, radial periodic loc z q (W n) ≤ C*Real.exp (-(n:ℝ))) (hc : 0 ≤ C) :
    radial periodic loc z q X ≤ 2*C := by
  have ht := (radial_cont periodic loc z q).continuousAt.tendsto.comp he.tendsto_sum_nat
  refine le_of_tendsto ht (Eventually.of_forall fun m => ?_)
  apply (shell_sum_cost _ _ _ _ _).trans
  apply (Finset.sum_le_sum fun n _ => hw n).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_decay _) hc).trans_eq (mul_comm _ _)

def kickPrice (e : ℕ) (q : ℝ) := 8*Real.exp ((q+1)*e)

theorem radial_kick (hh : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (hs : |s| ≤ smallTime μ q) (hq : 0 ≤ q) :
    radial periodic loc z q (kick (μ.β • energy h) s X) ≤ kickPrice e q * ‖X‖ := by
  refine le_trans (radial_series (C := 4*Real.exp ((q+1)*e)*‖X‖)
    (kick_series _ _ _) (fun n => ?_) (by positivity)) (le_of_eq (by unfold kickPrice; ring))
  apply (kick_piece hh hp hb hc hx hs hq n).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Nat.cast_nonneg _)))

theorem radial_kick_diff (hh : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (hs : |s| ≤ smallTime μ q) (hq : 0 ≤ q) :
    radial periodic loc z q (kick (μ.β • energy h) s X - kick (μ.β • energy h') s X) ≤
      2*kickPrice e q * Real.exp (-q*j) * ‖X‖ := by
  exact (radial_series ((kick_series _ _ _).sub (kick_series _ _ _))
    (kick_piece_diff hh hg he hp hb hc hx hs hq) (by positivity)).trans_eq
      (by unfold kickPrice; ring)

end Barrier.Thermal

