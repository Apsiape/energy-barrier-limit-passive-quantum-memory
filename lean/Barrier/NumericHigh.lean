import Barrier.NumericRecord
import Barrier.Storage

/-! `HighRecords`: at scales h ≥ L the reserve term vanishes, and once K·scale h < clock T the
record is at most K/h⁴. Also the common bounds on the border fee and the spatial term used for
Theorem A. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Numerics
set_option linter.unusedSectionVars false

open Production Grid Grid.Layout Shell Shell.Plane Schatten Ancilla

theorem fee_le (μ : Micro) (L n w : ℕ) :
    borderFee μ L n w ≤ 2 * μ.dim * μ.occupancy * ((μ.D : ℝ) ^ 2 * 300 ^ 2) * (w : ℝ) ^ 2 /
      (n : ℝ) ^ 2 := by
  unfold borderFee
  split_ifs
  · apply le_of_eq
    ring
  · positivity

theorem fee_zero (μ : Micro) {L n : ℕ} (hn : L ≤ n) (w : ℕ) : borderFee μ L n w = 0 := by
  unfold borderFee
  rw [if_neg (by omega)]

/-- The spatial term decays like n^{-(D+4)}. -/
theorem spatial_le (μ : Micro) {n : ℕ} (hn : 1 ≤ n) :
    spatial μ n ≤ meanCoeff * weightFactor μ * ((n : ℝ) ^ (μ.D + 4))⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : 0 ≤ weightFactor μ := by unfold weightFactor; positivity
  have hm := meanCoeff_pos
  unfold spatial remainderTerm
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_natCast (n : ℝ) (μ.D + 4)]
  have hle : (n : ℝ) ^ (((μ.D + 4 : ℕ) : ℝ)) ≤ (n : ℝ) ^ ((((4 * (μ.D + 4)) : ℕ) : ℝ) * (4/9)) := by
    apply Real.rpow_le_rpow_of_exponent_le hn'
    push_cast
    nlinarith
  have hpos : 0 < (n : ℝ) ^ (((μ.D + 4 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have := inv_anti₀ hpos hle
  calc meanCoeff * ((n : ℝ) ^ ((((4 * (μ.D + 4)) : ℕ) : ℝ) * (4/9)))⁻¹ * weightFactor μ
      ≤ meanCoeff * ((n : ℝ) ^ (((μ.D + 4 : ℕ) : ℝ)))⁻¹ * weightFactor μ := by gcongr
    _ = _ := by ring

theorem ceiling_mono {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    {V : Matrix (S × E) S ℂ} {y y' : ℝ} (h : CeilingAt V y) (hy : y ≤ y') : CeilingAt V y' := by
  obtain ⟨Z, hZ⟩ := h
  exact ⟨Z, fun R _ _ ρ hρ => (hZ R ρ hρ).trans hy⟩

theorem width_pos' {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < width c (2 + n) := by
  unfold width
  apply Nat.ceil_pos.mpr
  have : 1 < (2 : ℝ) + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact mul_pos hc (Real.log_pos this)

/-- Eventually 300 W(n) ≤ n. -/
theorem width_eventually {c : ℝ} (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 300 * width c (2 + n) ≤ n ∧ 2 ≤ n := by
  have hlo := Real.isLittleO_log_id_atTop.def (c := 1 / (600 * (c + 1))) (by positivity)
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 := ht.eventually hlo
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun n hn => ⟨?_, (hN n hn).2⟩⟩
  obtain ⟨hl, h2n⟩ := hN n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2n
  have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_pos (by linarith : (0:ℝ) < 2 + n)]
    at hl
  have hw := width_le_log hc (by omega : 1 ≤ n)
  have : (300 * width c (2 + n) : ℕ) ≤ (n : ℝ) := by
    push_cast
    have e : 300 * ((c + 1) * (1 / (600 * (c + 1)) * (2 + n))) = (2 + n) / 2 := by
      field_simp
      ring
    nlinarith
  exact_mod_cast this

theorem scale_eq (μ : Micro) (h : ℕ) : Static.scale (budget μ) (h : ℝ) = scale μ.D h := by
  unfold Static.scale scale Static.logPower bDim
  rfl

theorem scale_ge_one (D h : ℕ) (hh : 1 ≤ h) : 1 ≤ scale D h := by
  unfold scale
  have h1 : (1 : ℝ) ≤ (h : ℝ) ^ (D - 2) := one_le_pow₀ (by exact_mod_cast hh)
  have h2 : (1 : ℝ) ≤ Real.log (2 + (h : ℝ)) ^ bDim D := one_le_pow₀ (one_le_logH hh)
  nlinarith

/-- log T ≥ clock T − 2 for clock T ≥ 2. -/
theorem log_ge_clock {T : ℝ} (hT : 0 ≤ T) (hc : 2 ≤ clock T) : clock T - 2 ≤ Real.log T := by
  unfold clock at hc ⊢
  have h1 : 1 ≤ Real.log (1 + T) := by linarith
  have hT1 : 1 ≤ T := by
    by_contra hlt
    push_neg at hlt
    have : Real.log (1 + T) < 1 := by
      calc Real.log (1 + T) ≤ (1 + T) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ < 1 := by linarith
    linarith
  have h2 : Real.log (1 + T) ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

/-- The record at scales h ≥ L. -/
theorem high_records : HighRecords := by
  intro m b
  obtain ⟨C₀, c₀, C₁, N₀, hC₀, hc₀, hC₁, hrec⟩ := record_data m b
  obtain ⟨K₁, hK₁, hkey⟩ := keyG_le (budget m) hC₀ hc₀.le hC₁ (k := (m.D : ℝ) + 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := width_eventually hc₀.le
  set Ks := meanCoeff * weightFactor (budget m)
  have hKs : 0 ≤ Ks := by
    have := meanCoeff_pos
    have : 0 ≤ weightFactor (budget m) := by unfold weightFactor; positivity
    positivity
  refine ⟨max (K₁ + 3) (Ks + 3), max (max N₀ N₁) 1, by positivity, ?_⟩
  intro L hL Vtx _ _ periodic loc d h hl F gen P hd T hT0 E _ _ V hv _ n hn hLn hclock
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hsc := scale_ge_one m.D n hn1
  have hK3 : K₁ + 3 ≤ max (K₁ + 3) (Ks + 3) := le_max_left _ _
  have hclock2 : 2 ≤ clock T := by nlinarith
  have hlogT := log_ge_clock hT0 hclock2
  have hT : 0 < T := by
    have : 0 ≤ Real.log T := by nlinarith
    by_contra hT'
    have hT0' : T = 0 := le_antisymm (not_lt.mp hT') hT0
    rw [hT0'] at hclock
    unfold clock at hclock
    simp at hclock
    nlinarith
  have hG : keyG (budget m) C₀ c₀ C₁ ((m.D : ℝ) + 4) n ≤ Real.log T := by
    have := hkey n hn1
    rw [scale_eq] at this
    nlinarith
  have hc := hrec n ((m.D : ℝ) + 4) ((n : ℝ) ^ (m.D + 4))⁻¹ hnN₀ hn1 (by positivity)
    (width_pos' hc₀ n) (hN₁ n hnN₁).1 L hL Vtx periodic loc d h hl F gen P hd T hT0 E V hv hT hG
  refine ceiling_mono hc ?_
  rw [fee_zero _ hLn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hsp := spatial_le (budget m) hn1
  have hb : (budget m).D = m.D := rfl
  rw [hb] at hsp
  have hrp : (n : ℝ) ^ (-((m.D : ℝ) + 4)) = ((n : ℝ) ^ (m.D + 4))⁻¹ := by
    rw [Real.rpow_neg hn0.le, ← Real.rpow_natCast]
    push_cast
    rfl
  rw [hrp]
  have hLD : (L : ℝ) ^ m.D ≤ (n : ℝ) ^ m.D :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hLn) _
  have hinv : (n : ℝ) ^ m.D * ((n : ℝ) ^ (m.D + 4))⁻¹ = ((n : ℝ) ^ 4)⁻¹ := by
    rw [pow_add]
    field_simp
  have hpos : 0 ≤ ((n : ℝ) ^ (m.D + 4))⁻¹ := by positivity
  calc (L : ℝ) ^ m.D * (0 + spatial (budget m) n + ((n : ℝ) ^ (m.D + 4))⁻¹ +
        2 * ((n : ℝ) ^ (m.D + 4))⁻¹)
      ≤ (n : ℝ) ^ m.D * ((Ks + 3) * ((n : ℝ) ^ (m.D + 4))⁻¹) := by
        have hsp0 : 0 ≤ spatial (budget m) n := by
          unfold spatial remainderTerm weightFactor
          have := meanCoeff_pos
          positivity
        apply mul_le_mul hLD _ (by positivity) (by positivity)
        nlinarith
    _ = (Ks + 3) * ((n : ℝ) ^ 4)⁻¹ := by rw [← hinv]; ring
    _ ≤ max (K₁ + 3) (Ks + 3) * ((n : ℝ) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = max (K₁ + 3) (Ks + 3) / (n : ℝ) ^ 4 := by rw [div_eq_mul_inv]

end Barrier.Numerics
