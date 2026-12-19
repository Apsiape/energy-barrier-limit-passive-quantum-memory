import Barrier.SiteAgreement

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {b : Bounds} {β : ℝ} {j : ℕ}

def site_layers (hl : LocalBounds μ L periodic loc h) (x : S)
    {w : ℝ} (hw : ((j:ℝ)+1)*μ.r ≤ w) :
    Layers h ∅ (region periodic loc {x} w) j where
  layer := (spatial_layers hl {x} hw).layer
  start _ _ hd := (hd (by simp)).elim
  mono := (spatial_layers hl {x} hw).mono
  nextLayer := (spatial_layers hl {x} hw).nextLayer
  stop := (spatial_layers hl {x} hw).stop

theorem site_start (hl : LocalBounds μ L periodic loc h) (x : S)
    {w : ℝ} (hw : ((j:ℝ)+1)*μ.r ≤ w) : x ∈ (site_layers hl x hw).layer 0 := by
  apply region_contains
  · simpa using (zero_le_one.trans μ.range_ge)
  · simp

def active (h : Interaction d) (U : Finset S) : Interaction d where
  count := h.count
  supp := h.supp
  term i := if h.supp i ⊆ U ∧ (h.supp i).Nonempty then h.term i else 0
  herm i := by split; exact h.herm i; exact isHermitian_zero
  localTerm i := by
    split
    · exact h.localTerm i
    · exact ⟨0,by ext; simp [embed]⟩

theorem active_local (hl : LocalBounds μ L periodic loc h) (U : Finset S) :
    LocalBounds μ L periodic loc (active h U) := by
  refine ⟨hl.1,hl.2.1,fun i => ⟨?_,(hl.2.2 i).2⟩⟩
  change ‖if h.supp i ⊆ U ∧ (h.supp i).Nonempty then h.term i else 0‖ ≤ _
  split
  · exact (hl.2.2 i).1
  simpa using (norm_nonneg _).trans (hl.2.2 i).1

theorem active_center (h : Interaction d) (β : ℝ) (U : Finset S) :
    β • energy (active h U) = centered h β U := by
  rw [energy,Finset.smul_sum,centered,inside_eq,inside_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (h.supp i).eq_empty_or_nonempty with he | he
  · simp [active,he]
  simp [active,he,he.ne_empty,smul_ite]

theorem active_inside {Q : Finset S} (hq : Q ⊆ U) :
    inside (active h U) β Q = centered h β Q := by
  rw [inside_eq,← active_center,energy,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : h.supp i ⊆ Q
  · simp [active,hi,hi.trans hq]
  simp [active,hi]

theorem decay_le_one (μ : Micro) : decayRate μ ≤ 1 := by
  rw [decayRate,div_le_iff₀ (zero_lt_one.trans_le μ.range_ge),one_mul]
  linarith [μ.range_ge,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem layer_depth (μ : Micro) {w : ℝ} (hwr : μ.r ≤ w) :
    ∃ j : ℕ, (j+1:ℝ)*μ.r ≤ w ∧ (1/2:ℝ)^j ≤ 4 * Real.exp (-decayRate μ * w) := by
  have hr := zero_lt_one.trans_le μ.range_ge
  let j := ⌊w / μ.r⌋₊ - 1
  have hfl : 1 ≤ ⌊w / μ.r⌋₊ := Nat.le_floor (by simpa using (one_le_div hr).mpr hwr)
  have he : (j:ℝ)+1 = (⌊w / μ.r⌋₊:ℝ) := by exact_mod_cast Nat.sub_add_cancel hfl
  refine ⟨j,(le_div_iff₀ hr).mp (he.le.trans (Nat.floor_le
    (div_nonneg (hr.le.trans hwr) hr.le))),layer_decay μ ?_⟩
  linarith [Nat.lt_floor_add_one (w/μ.r)]

end Schatten
end Barrier

