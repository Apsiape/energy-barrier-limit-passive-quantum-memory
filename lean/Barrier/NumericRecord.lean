import Barrier.NumericScale

/-! The record at one scale n: with the constants of Theorem C and Proposition 4.7, for every
n ≥ N₀ with 0 < W and 300 W ≤ n, every allowed system and every wait T with
keyG n ≤ log T, one POVM gives the ceiling L^D (borderFee + spatial + n^{-k} + 2ε). -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten Ancilla

theorem record_data (μ : Micro) (b : Bath) : ∃ C₀ c₀ C₁ : ℝ, ∃ N₀ : ℕ,
    0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (k ε : ℝ), N₀ ≤ n → 1 ≤ n → 0 < ε →
      0 < width c₀ (2 + n) → 300 * width c₀ (2 + n) ≤ n →
      AtWait μ b fun _ E _ _ _ _ L T _ V => 0 < T →
        keyG (budget μ) C₀ c₀ C₁ k n ≤ Real.log T →
        CeilingAt V ((L : ℝ) ^ μ.D * (borderFee (budget μ) L n (width c₀ (2 + n)) +
          spatial (budget μ) n + (n : ℝ) ^ (-k) + 2 * ε)) := by
  obtain ⟨c₁, hc₁, hTC⟩ := TheoremC (budget μ)
  obtain ⟨C₁, hC₁, hprod⟩ := produced_at μ b
  set C₀ := max (Resolution.threshold (budget μ)) (1 / s₀ (uniformBounds μ)) with hC₀def
  have hC₀ : 0 < C₀ := lt_max_of_lt_left (Resolution.threshold_pos _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hTC C₀ (le_max_left _ _) c₁ le_rfl)
  refine ⟨C₀, c₁, C₁, N₀, hC₀, hc₁, hC₁, fun n k ε hn hn1 hε hw hs => ?_⟩
  intro L hL Vtx _ _ periodic loc d h hl F gen P hd T hT0 E _ _ V hv hT hG
  set p := exponent (budget μ) C₀ c₁ (2 + n) with hpdef
  have hp : 1 / s₀ (uniformBounds μ) ≤ p :=
    (le_max_right _ _).trans (exponent_ge (budget μ) hC₀.le c₁ _)
  have hp0 : 0 < p := hC₀.trans_le (exponent_ge (budget μ) hC₀.le c₁ _)
  have ht := hprod p hp L Vtx periodic loc d h hl hL F gen P hd T hT
  have hy : 0 ≤ C₁ * p ^ 2 * T ^ (-(2 / p)) := by
    have := Real.rpow_nonneg hT.le (-(2 / p))
    positivity
  have hL0 : 0 < L := by omega
  have hLD : (0 : ℝ) < (L : ℝ) ^ μ.D := by
    have : (0 : ℝ) < L := by exact_mod_cast hL0
    positivity
  refine at_scale (hN₀ n hn) hw hs hp0 hL0 hl F hv hε hy ht ?_
  refine mul_lt_mul_of_pos_left ?_ hLD
  have hps := price_small (budget μ) hC₀ hC₁ hn1 hT hG
  unfold density estimate
  dsimp only
  linarith

end Barrier.Numerics
