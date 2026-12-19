import Barrier.Reduction
import Barrier.Cutoff
import Barrier.Purification
import Barrier.CutChain

/-! Bounded clocks, including T = 0, in Theorem A. Any measurement leaves conditional mutual
information at most twice the log-dimension of the system, which is extensive. On a bounded
range of clocks the rate is bounded below, so Theorem A follows from the estimate at all
sufficiently large clocks. -/

noncomputable section
open Matrix TwoD
namespace Barrier
set_option linter.unusedSectionVars false

/-- A lower bound for the rate on the clock range [1, u₀]. -/
def rateFloor (D : ℕ) (c u₀ : ℝ) : ℝ :=
  if D = 2 then Real.exp (-c * u₀ ^ (1/4 : ℝ)) else u₀ ^ (-2 / ((D : ℝ) - 2))

theorem rateFloor_pos (D : ℕ) (c : ℝ) {u₀ : ℝ} (hu : 0 < u₀) : 0 < rateFloor D c u₀ := by
  unfold rateFloor
  split
  · positivity
  · exact Real.rpow_pos_of_pos hu _

theorem rate_ge_floor {D : ℕ} {c u u₀ : ℝ} (hc : 0 < c) (hD : 2 ≤ D) (hu : 1 ≤ u)
    (hu₀ : u ≤ u₀) : rateFloor D c u₀ ≤ rate D c u := by
  unfold rateFloor rate
  split
  · apply Real.exp_le_exp.mpr
    have h : u ^ (1/4:ℝ) ≤ u₀ ^ (1/4:ℝ) := Real.rpow_le_rpow (by linarith) hu₀ (by norm_num)
    nlinarith
  · rename_i hne
    have hD3 : (3:ℝ) ≤ D := by exact_mod_cast (show 3 ≤ D by omega)
    have hneg : -2 / ((D:ℝ) - 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    have h1 : u₀ ^ (-2 / ((D:ℝ) - 2)) ≤ u ^ (-2 / ((D:ℝ) - 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hu₀ hneg
    have hlog : 1 ≤ Real.log (2 + u) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h2 : 1 ≤ Real.log (2 + u) ^ (2 + 2 * (bDim D : ℝ) / ((D:ℝ) - 2)) :=
      Real.one_le_rpow hlog (by have : (0:ℝ) < (D:ℝ) - 2 := by linarith
                                positivity)
    calc u₀ ^ (-2 / ((D:ℝ) - 2)) ≤ u ^ (-2 / ((D:ℝ) - 2)) := h1
      _ = u ^ (-2 / ((D:ℝ) - 2)) * 1 := (mul_one _).symm
      _ ≤ u ^ (-2 / ((D:ℝ) - 2)) * Real.log (2 + u) ^ (2 + 2 * (bDim D : ℝ) / ((D:ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith) _)

variable {Vtx : Type} [Fintype Vtx] [DecidableEq Vtx]

theorem sites_le {m : Micro} {L : ℕ} {periodic : Bool} {loc : Vtx → Point m L} {d : Sites Vtx}
    {h : Interaction d} (hl : LocalBounds m L periodic loc h) :
    (Fintype.card Vtx : ℝ) ≤ m.occupancy * (L : ℝ) ^ m.D := by
  have hc : Fintype.card Vtx = ∑ a : Point m L, (Finset.univ.filter fun i => loc i = a).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (loc i))
  have hb : ∑ a : Point m L, (Finset.univ.filter fun i => loc i = a).card ≤
      ∑ _a : Point m L, m.occupancy := Finset.sum_le_sum fun a _ => hl.1 a
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hb
  have hp : Fintype.card (Point m L) = L ^ m.D := by simp [Point]
  rw [hp] at hb
  rw [hc]
  calc ((∑ a : Point m L, (Finset.univ.filter fun i => loc i = a).card : ℕ) : ℝ) ≤
      ((L ^ m.D * m.occupancy : ℕ) : ℝ) := by exact_mod_cast hb
    _ = m.occupancy * (L : ℝ) ^ m.D := by push_cast; ring

theorem log_card_config {m : Micro} {L : ℕ} {periodic : Bool} {loc : Vtx → Point m L}
    {d : Sites Vtx} {h : Interaction d} (hl : LocalBounds m L periodic loc h) :
    Real.log (Fintype.card (Config d)) ≤
      m.occupancy * (L : ℝ) ^ m.D * Real.log (max m.dim 1) := by
  have hcard : (Fintype.card (Config d) : ℝ) = ∏ x, (d.dim x : ℝ) := by
    simp [Config, Local, Fintype.card_pi]
  rw [hcard, Real.log_prod (fun x _ => by exact_mod_cast (d.pos x).ne')]
  have hx : ∀ x, Real.log (d.dim x) ≤ Real.log (max m.dim 1) := by
    intro x
    apply Real.log_le_log (by exact_mod_cast d.pos x)
    have := (hl.2.1 x).1
    exact_mod_cast le_max_of_le_left this
  have hl0 : 0 ≤ Real.log (max m.dim 1) := Real.log_nonneg (by exact_mod_cast le_max_right _ _)
  calc ∑ x, Real.log (d.dim x) ≤ ∑ _x : Vtx, Real.log (max m.dim 1) :=
        Finset.sum_le_sum fun x _ => hx x
    _ = Fintype.card Vtx * Real.log (max m.dim 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ m.occupancy * (L : ℝ) ^ m.D * Real.log (max m.dim 1) :=
        mul_le_mul_of_nonneg_right (sites_le hl) hl0

/-- The trivial extensive record. -/
theorem trivial_record {m : Micro} {L : ℕ} {periodic : Bool} {loc : Vtx → Point m L}
    {d : Sites Vtx} {h : Interaction d} (hl : LocalBounds m L periodic loc h) (hL : 1 ≤ L)
    {E : Type} [Fintype E] [DecidableEq E] (V : Matrix (Config d × E) (Config d) ℂ)
    (hv : Vᴴ * V = 1) (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × Config d))
    (hρ : State ρ) :
    cmi (observe (trivialPOVM E) (output V ρ)) / (L : ℝ) ^ m.D ≤
      2 * m.occupancy * Real.log (max m.dim 1) := by
  have hτ : State (observe (trivialPOVM E) (output V ρ)) := (hρ.extend_iso hv).observed _
  have hf : State (flipCut (observe (trivialPOVM E) (output V ρ))) := hτ.relabel _
  have hc := hf.cmi_upper
  rw [cmi_flip hτ] at hc
  have hLp : (0 : ℝ) < (L : ℝ) ^ m.D := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  rw [div_le_iff₀ hLp]
  calc cmi (observe (trivialPOVM E) (output V ρ)) ≤ 2 * Real.log (Fintype.card (Config d)) := hc
    _ ≤ 2 * (m.occupancy * (L : ℝ) ^ m.D * Real.log (max m.dim 1)) := by
        linarith [log_card_config hl]
    _ = 2 * m.occupancy * Real.log (max m.dim 1) * (L : ℝ) ^ m.D := by ring

/-- Theorem A follows from the common record at all sufficiently large clocks. -/
theorem theoremA_of_large
    (large : ∀ (m : Micro) (b : Bath), ∃ c C u₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ u₀ ∧
      AtWait m b fun S E _ _ _ _ L T _ V => u₀ ≤ clock T →
        ∃ P : POVM E, ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
          State ρ → cmi (observe P (output V ρ)) / ((L : ℝ)^m.D) ≤
            C * rate m.D c (clock T)) :
    TheoremA_statement := by
  apply theoremA_of_record
  intro m b
  obtain ⟨c, C, u₀, hc, hC, hu₀, hrec⟩ := large m b
  set K₀ := 2 * (m.occupancy : ℝ) * Real.log (max m.dim 1)
  have hK₀ : 0 ≤ K₀ := by
    have : 0 ≤ Real.log (max m.dim 1) := Real.log_nonneg (by exact_mod_cast le_max_right _ _)
    positivity
  have hf := rateFloor_pos m.D c (by linarith : (0:ℝ) < u₀)
  refine ⟨c, max C (K₀ / rateFloor m.D c u₀) + 1, hc,
    by linarith [le_max_left C (K₀ / rateFloor m.D c u₀)], ?_⟩
  intro L hL Vtx _ _ periodic loc d h hl F gen P hp T ht E _ _ V hv
  have hr := rate_pos (D := m.D) c (clock_ge_one ht)
  by_cases hT : u₀ ≤ clock T
  · obtain ⟨Q, hQ⟩ := hrec L hL Vtx periodic loc d h hl F gen P hp T ht E V hv hT
    refine ⟨Q, fun R _ _ ρ hρ => (hQ R ρ hρ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C (K₀ / rateFloor m.D c u₀)]) hr.le
  · refine ⟨trivialPOVM E, fun R _ _ ρ hρ => (trivial_record hl hL V hv.1 R ρ hρ).trans ?_⟩
    have hfl := rate_ge_floor hc m.high (clock_ge_one ht) (le_of_lt (not_le.mp hT))
    have h1 : K₀ ≤ K₀ / rateFloor m.D c u₀ * rate m.D c (clock T) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf]
      exact mul_le_mul_of_nonneg_left hfl hK₀
    have h2 : K₀ / rateFloor m.D c u₀ * rate m.D c (clock T) ≤
        (max C (K₀ / rateFloor m.D c u₀) + 1) * rate m.D c (clock T) :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_right C (K₀ / rateFloor m.D c u₀)]) hr.le
    exact h1.trans h2

end Barrier
