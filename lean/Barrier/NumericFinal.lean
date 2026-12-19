import Barrier.NumericChoose
import Barrier.SmallClock
import Barrier.BellBound

/-! Theorems A and B. The record at the chosen scale gives the density bound at all large
clocks (`large_records`), which is the hypothesis of `theoremA_of_large`; Theorem B follows
from Theorem A, `HighRecords` and `BellLower`. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten Ancilla

/-- The common record at all large clocks. -/
theorem large_records : ∀ (m : Micro) (b : Bath), ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ u₀ ∧
    AtWait m b fun S E _ _ _ _ L T _ V => u₀ ≤ clock T →
      ∃ P : POVM E, ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
        State ρ → cmi (observe P (output V ρ)) / ((L : ℝ) ^ m.D) ≤
          C * rate m.D c (clock T) := by
  intro m b
  obtain ⟨C₀, c₀, C₁, N₀, hC₀, hc₀, hC₁, hrec⟩ := record_data m b
  obtain ⟨K₁, hK₁, hkey⟩ := keyG_le (budget m) hC₀ hc₀.le hC₁ (k := (m.D : ℝ) + 4)
    (by positivity)
  obtain ⟨N₁, hN₁⟩ := width_eventually hc₀.le
  set Kb := 2 * ((budget m).dim : ℝ) * (budget m).occupancy * (((budget m).D : ℝ) ^ 2 * 300 ^ 2)
  set Ks := meanCoeff * weightFactor (budget m)
  have hKb : 0 ≤ Kb := by positivity
  have hKs : 0 ≤ Ks := by
    have := meanCoeff_pos
    have : 0 ≤ weightFactor (budget m) := by unfold weightFactor; positivity
    positivity
  set K₃ := Kb * (c₀ + 1) ^ 2 + Ks + 3
  have hK₃ : 0 < K₃ := by positivity
  set N := max (max N₀ N₁) 1
  have hch : ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 4 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ n : ℕ, N ≤ n ∧
      1 ≤ n ∧ K₁ * scale m.D n ≤ u - 2 ∧
        K₃ * Real.log (2 + n) ^ 2 / (n : ℝ) ^ 2 ≤ C * rate m.D c u := by
    by_cases hD : m.D = 2
    · rw [hD]
      exact choose2 hK₁ hK₃ N
    · exact choose3 (by have := m.high; omega) hK₁ hK₃ N
  obtain ⟨c, C, u₀, hc, hC, hu₀, hcho⟩ := hch
  refine ⟨c, C, u₀, hc, hC, by linarith, ?_⟩
  intro L hL Vtx _ _ periodic loc d h hl F gen P hd T hT0 E _ _ V hv hu
  obtain ⟨n, hnN, hn1, hscale, hrate⟩ := hcho (clock T) hu
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hclock : 2 ≤ clock T := by linarith
  have hlogT := log_ge_clock hT0 hclock
  have hT : 0 < T := by
    by_contra hT'
    have hT00 : T = 0 := le_antisymm (not_lt.mp hT') hT0
    rw [hT00] at hclock
    unfold clock at hclock
    (simp at hclock) <;> linarith
  have hG : keyG (budget m) C₀ c₀ C₁ ((m.D : ℝ) + 4) n ≤ Real.log T := by
    have := hkey n hn1
    rw [scale_eq] at this
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨Z, hZ⟩ := hrec n ((m.D : ℝ) + 4) ((n : ℝ) ^ 2)⁻¹ hnN₀ hn1 (by positivity)
    (width_pos' hc₀ n) (hN₁ n hnN₁).1 L hL Vtx periodic loc d h hl F gen P hd T hT0 E V hv hT hG
  refine ⟨Z, fun R _ _ ρ hρ => ?_⟩
  have hcmi := hZ R ρ hρ
  have hL0 : (0 : ℝ) < (L : ℝ) ^ m.D := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  rw [div_le_iff₀ hL0]
  -- the per-volume record at scale n
  have hlog1 := one_le_logH hn1
  set ℓ := Real.log (2 + n)
  have hw := width_le_log hc₀.le hn1
  have hfee := fee_le (budget m) L n (width c₀ (2 + n))
  have hsp := spatial_le (budget m) hn1
  have hb : (budget m).D = m.D := rfl
  rw [hb] at hsp
  have hinv : ((n : ℝ) ^ (m.D + 4))⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hn' (by omega))
  have hrp : (n : ℝ) ^ (-((m.D : ℝ) + 4)) = ((n : ℝ) ^ (m.D + 4))⁻¹ := by
    rw [Real.rpow_neg hn0.le, ← Real.rpow_natCast]
    push_cast
    rfl
  have hl2 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hlog1
  have hW2 : (width c₀ (2 + n) : ℝ) ^ 2 ≤ (c₀ + 1) ^ 2 * ℓ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hsum : borderFee (budget m) L n (width c₀ (2 + n)) + spatial (budget m) n +
      (n : ℝ) ^ (-((m.D : ℝ) + 4)) + 2 * ((n : ℝ) ^ 2)⁻¹ ≤ K₃ * ℓ ^ 2 / (n : ℝ) ^ 2 := by
    rw [hrp]
    have h1 : borderFee (budget m) L n (width c₀ (2 + n)) ≤ Kb * (c₀ + 1) ^ 2 * ℓ ^ 2 / (n : ℝ) ^ 2 := by
      refine hfee.trans ?_
      rw [div_le_div_iff_of_pos_right hn2]
      calc 2 * ((budget m).dim : ℝ) * (budget m).occupancy * (((budget m).D : ℝ) ^ 2 * 300 ^ 2) *
            (width c₀ (2 + n) : ℝ) ^ 2 = Kb * (width c₀ (2 + n) : ℝ) ^ 2 := rfl
        _ ≤ Kb * ((c₀ + 1) ^ 2 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hW2 hKb
        _ = Kb * (c₀ + 1) ^ 2 * ℓ ^ 2 := by ring
    have h2 : spatial (budget m) n ≤ Ks * ℓ ^ 2 / (n : ℝ) ^ 2 := by
      refine hsp.trans ?_
      rw [div_eq_mul_inv]
      calc meanCoeff * weightFactor (budget m) * ((n : ℝ) ^ (m.D + 4))⁻¹
          ≤ Ks * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hKs
        _ ≤ Ks * ℓ ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
            have : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl2 this) hKs
            linarith
    have h3 : ((n : ℝ) ^ (m.D + 4))⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹ ≤ 3 * ℓ ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_eq_mul_inv]
      have : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
      have hm := mul_le_mul_of_nonneg_right hl2 this
      linarith
    calc borderFee (budget m) L n (width c₀ (2 + n)) + spatial (budget m) n +
          ((n : ℝ) ^ (m.D + 4))⁻¹ + 2 * ((n : ℝ) ^ 2)⁻¹
        ≤ Kb * (c₀ + 1) ^ 2 * ℓ ^ 2 / (n : ℝ) ^ 2 + Ks * ℓ ^ 2 / (n : ℝ) ^ 2 +
            3 * ℓ ^ 2 / (n : ℝ) ^ 2 := by linarith
      _ = K₃ * ℓ ^ 2 / (n : ℝ) ^ 2 := by ring
  calc cmi (observe Z (output V ρ)) ≤ (L : ℝ) ^ m.D *
        (borderFee (budget m) L n (width c₀ (2 + n)) + spatial (budget m) n +
          (n : ℝ) ^ (-((m.D : ℝ) + 4)) + 2 * ((n : ℝ) ^ 2)⁻¹) := hcmi
    _ ≤ (L : ℝ) ^ m.D * (C * rate m.D c (clock T)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hrate) hL0.le
    _ = C * rate m.D c (clock T) * (L : ℝ) ^ m.D := by ring

end Barrier.Numerics

namespace Barrier

/-- Theorem A. -/
theorem TheoremA : TheoremA_statement := theoremA_of_large Numerics.large_records

/-- Theorem B. -/
theorem TheoremB : TheoremB_statement := theoremB_of_high TheoremA Numerics.high_records

end Barrier
