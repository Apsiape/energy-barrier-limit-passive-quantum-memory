import Barrier.SummedTests
import Barrier.ProduceLimit
import Barrier.WaitTransfer
import Barrier.LocalConclusion

/-! The numerical input of Theorem A, first part. `produced_at` feeds Proposition 4.7 into
`Ancilla.Produced` with Y = C₁ p² T^{-2/p}. `price_small` is the exact cancellation behind the
choice of scale: if log T ≥ keyG n, the production term of the record estimate,
2·price·(multiplicity·Y)^{1/72}, is at most n^{-k}. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten

/-- Proposition 4.7 in the form of `Ancilla.Produced`. -/
theorem produced_at (μ : Micro) (b : Bath) : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ p : ℝ, 1 / s₀ (uniformBounds μ) ≤ p →
      ∀ (L : ℕ) (Vtx : Type) [Fintype Vtx] [DecidableEq Vtx] (periodic : Bool)
        (loc : Vtx → Point μ L) (d : Sites Vtx) (h : Interaction d),
      LocalBounds μ L periodic loc h → 1 ≤ L →
      ∀ (F : Tests d) (M : ℝ → SuperC (Config d)) (R : Propagator (Config d)),
      Dynamics b μ.β (energy h) F M R → ∀ T : ℝ, 0 < T →
      Ancilla.Produced F (μ.β • energy h) p ((L : ℝ) ^ μ.D * (C₁ * p ^ 2 * T ^ (-(2 / p))))
        (R T 0) := by
  obtain ⟨C₁, hC₁, hs⟩ := summed_tests μ b
  refine ⟨C₁, hC₁, fun p hp L Vtx _ _ periodic loc d h hl hL F M R hd T hT => ?_⟩
  have hp1 : 1 < p := by
    have h4 : 4 ≤ 1 / s₀ (uniformBounds μ) := by
      rw [le_div_iff₀ (s0_pos _)]
      linarith [s0_le (uniformBounds μ)]
    linarith
  refine produce (energy_herm h μ.β) hd hT.le hp1 fun ρ hρ hpd => ?_
  obtain ⟨t, ht, V, hV⟩ := hs p hp L Vtx periodic loc d h hl hL F M R hd T hT ρ hρ hpd
  exact ⟨t, ht, V, hV.trans (le_of_eq (by ring))⟩

/-- The exponent dominates C₀. -/
theorem exponent_ge (μ : Micro) {C : ℝ} (hC : 0 ≤ C) (c H : ℝ) : C ≤ exponent μ C c H := by
  unfold exponent multiple
  have h1 : (1 : ℝ) ≤ (1 + (width c H : ℝ)) ^ μ.D := one_le_pow₀ (by
    have := Nat.cast_nonneg (α := ℝ) (width c H)
    linarith)
  have h2 := Nat.le_ceil (C * (1 + (width c H : ℝ)) ^ μ.D / 2)
  nlinarith

/-- The polynomial part of the production term of the record estimate. -/
def piPoly (μ : Micro) (C₀ c₀ C₁ : ℝ) (n : ℕ) : ℝ :=
  2 * meanCoeff * largest μ n *
    (Static.bound μ C₀ c₀ * (n : ℝ) ^ Static.power μ C₀ c₀) ^ (4/9 : ℝ) *
    ((Layout.multiplicity μ (Static.radius μ C₀ c₀ (2 + n)) : ℝ) *
      (C₁ * exponent μ C₀ c₀ (2 + n) ^ 2)) ^ (1/72 : ℝ)

/-- The threshold on log T beyond which the production term is at most n^{-k}. -/
def keyG (μ : Micro) (C₀ c₀ C₁ k : ℝ) (n : ℕ) : ℝ :=
  16 * Static.bound μ C₀ c₀ * Static.scale μ n +
    36 * exponent μ C₀ c₀ (2 + n) * (Real.log (piPoly μ C₀ c₀ C₁ n) + k * Real.log n)

theorem largest_pos (μ : Micro) (n : ℕ) : 0 < largest μ n := by
  unfold largest size
  positivity

theorem piPoly_pos (μ : Micro) {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {n : ℕ}
    (hn : 1 ≤ n) : 0 < piPoly μ C₀ c₀ C₁ n := by
  have hm := meanCoeff_pos
  have hl := largest_pos μ n
  have hb := Static.bound_pos μ C₀ c₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := (hC₀.trans_le (exponent_ge μ hC₀.le c₀ (2 + n)))
  have hmu : (0 : ℝ) < (Layout.multiplicity μ (Static.radius μ C₀ c₀ (2 + n)) : ℝ) := by
    unfold Layout.multiplicity
    positivity
  unfold piPoly
  positivity

/-- The exact cancellation: beyond keyG the production term is at most n^{-k}. -/
theorem price_small (μ : Micro) {C₀ c₀ C₁ k T : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {n : ℕ}
    (hn : 1 ≤ n) (hT : 0 < T) (hG : keyG μ C₀ c₀ C₁ k n ≤ Real.log T) :
    2 * price μ C₀ c₀ n * ((Layout.multiplicity μ (Static.radius μ C₀ c₀ (2 + n)) : ℝ) *
      (C₁ * exponent μ C₀ c₀ (2 + n) ^ 2 * T ^ (-(2 / exponent μ C₀ c₀ (2 + n))))) ^ (1/72 : ℝ)
      ≤ (n : ℝ) ^ (-k) := by
  set p := exponent μ C₀ c₀ (2 + n) with hpdef
  set B := Static.bound μ C₀ c₀
  set P0 := piPoly μ C₀ c₀ C₁ n with hPdef
  have hp : 0 < p := hC₀.trans_le (exponent_ge μ hC₀.le c₀ (2 + n))
  have hb := Static.bound_pos μ C₀ c₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 : 0 < P0 := piPoly_pos μ hC₀ hC₁ hn
  have hmu : (0 : ℝ) < (Layout.multiplicity μ (Static.radius μ C₀ c₀ (2 + n)) : ℝ) := by
    unfold Layout.multiplicity
    positivity
  set m := (Layout.multiplicity μ (Static.radius μ C₀ c₀ (2 + n)) : ℝ)
  have hTp : T ^ (-(2 / p)) = Real.exp (-(2 / p) * Real.log T) := by
    rw [Real.rpow_def_of_pos hT, mul_comm]
  have hmult : multiplier μ C₀ c₀ n = B * (n : ℝ) ^ Static.power μ C₀ c₀ *
      Real.exp (B * (1 / p) * Static.scale μ n) := rfl
  have e1 : (multiplier μ C₀ c₀ n) ^ (4/9 : ℝ) = (B * (n : ℝ) ^ Static.power μ C₀ c₀) ^ (4/9 : ℝ) *
      Real.exp (4/9 * (B * (1 / p) * Static.scale μ n)) := by
    rw [hmult, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have e2 : (m * (C₁ * p ^ 2 * T ^ (-(2 / p)))) ^ (1/72 : ℝ) =
      (m * (C₁ * p ^ 2)) ^ (1/72 : ℝ) * Real.exp (1/72 * (-(2 / p) * Real.log T)) := by
    rw [hTp, ← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have e3 : 2 * price μ C₀ c₀ n * (m * (C₁ * p ^ 2 * T ^ (-(2 / p)))) ^ (1/72 : ℝ) =
      P0 * Real.exp ((1 / p) * (4/9 * B * Static.scale μ n - Real.log T / 36)) := by
    rw [e2, price, e1, hPdef, piPoly, ← hpdef]
    have : Real.exp (4/9 * (B * (1 / p) * Static.scale μ n)) *
        Real.exp (1/72 * (-(2 / p) * Real.log T)) =
        Real.exp ((1 / p) * (4/9 * B * Static.scale μ n - Real.log T / 36)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← this]
    ring
  rw [e3]
  have hk : (1 / p) * (4/9 * B * Static.scale μ n - Real.log T / 36) ≤
      -(Real.log P0 + k * Real.log n) := by
    have hG' : 16 * B * Static.scale μ n + 36 * p * (Real.log P0 + k * Real.log n) ≤
        Real.log T := hG
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
    nlinarith
  calc P0 * Real.exp ((1 / p) * (4/9 * B * Static.scale μ n - Real.log T / 36))
      ≤ P0 * Real.exp (-(Real.log P0 + k * Real.log n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) hP0.le
    _ = (n : ℝ) ^ (-k) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hP0, Real.rpow_def_of_pos hn',
          ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
        congr 1
        ring

end Barrier.Numerics
