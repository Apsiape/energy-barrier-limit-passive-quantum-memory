import Barrier.PhysicalSites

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

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}
variable {U : Finset S} {j : ℕ}


variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

def decayRate (μ : Micro) := Real.log 2 / μ.r

theorem decayRate_pos (μ : Micro) : 0 < decayRate μ :=
  div_pos (Real.log_pos (by norm_num)) (zero_lt_one.trans_le μ.range_ge)

theorem layer_decay (μ : Micro) {w : ℝ} {j : ℕ} (hj : w/μ.r ≤ j + (2:ℝ)) :
    (1/2:ℝ)^j ≤ 4 * Real.exp (-decayRate μ * w) := by
  have hr : 0 < μ.r := zero_lt_one.trans_le μ.range_ge
  have he : (1/2:ℝ)^j = Real.exp (j * -Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have he' : (4:ℝ) = Real.exp (Real.log 2 + Real.log 2) := by
    rw [Real.exp_add,Real.exp_log (by norm_num)]; norm_num
  rw [he,he',← Real.exp_add,Real.exp_le_exp,decayRate]
  rw [show -(Real.log 2 / μ.r)*w = -(Real.log 2)*(w/μ.r) by ring]
  linarith [mul_le_mul_of_nonneg_left hj (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

def errorScale (μ : Micro) (P : Finset S) :=
  256 * (1 + P.card * ((uniformBounds μ).I₀ : ℝ) * (uniformBounds μ).J₀)

theorem errorScale_lower (μ : Micro) (P : Finset S) : 256 ≤ errorScale μ P := by
  have hj : 0 ≤ (uniformBounds μ).J₀ := zero_le_one.trans (uniformBounds μ).hJ
  unfold errorScale
  linarith [show 0 ≤ (P.card : ℝ) * (uniformBounds μ).I₀ * (uniformBounds μ).J₀ by positivity]

theorem spatial_truncation {R : Finset S} (hl : Physical μ L periodic loc h R)
    (hP : P ⊆ R)
    {w : ℝ} (hw : 0 ≤ w) {m : ℕ} (hm : 0 < m)
    (hs : (1 / (2 * (m:ℝ))) * adCost (uniformBounds μ) * 8 ≤ 1/2)
    {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let G := boltz (1/p) (inside h μ.β (region periodic loc P w ∩ R))
    ∃ Y : Alg d, Supported d Pᶜ Y ∧ Y.PosSemidef ∧ State ((G*Y*G)^m) ∧
      traceNorm (ρ - (G*Y*G)^m) ≤
        4*p*avoid p (μ.β • energy h) P (target p (μ.β • energy h) ρ) +
        errorScale μ P * Real.exp (-decayRate μ * w) := by
  intro p G
  have hr : 0 < μ.r := zero_lt_one.trans_le μ.range_ge
  have hu := clip_contains periodic loc hP hw
  have hh : Bounded (uniformBounds (wide μ d)) μ.β h := hl.bounds.toBounded
  by_cases hwr : μ.r ≤ w
  · let j := ⌊w / μ.r⌋₊ - 1
    have hfl : 1 ≤ ⌊w / μ.r⌋₊ := Nat.le_floor (by simpa using (one_le_div hr).mpr hwr)
    have he : (j:ℝ)+1 = (⌊w / μ.r⌋₊:ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hfl
    have hd : ((j:ℝ)+1)*μ.r ≤ w := (le_div_iff₀ hr).mp
      (he.le.trans (Nat.floor_le (div_nonneg hw hr.le)))
    have hd' : w/μ.r ≤ j + (2:ℝ) := by linarith [Nat.lt_floor_add_one (w/μ.r)]
    obtain ⟨Y,hy,hz,hg,hb⟩ := relative_truncation hh hu (clip_layers hl.live (spatial_layers hl.bounds P hd)) hm hs hρ
    refine ⟨Y,hy,hz,hg,hb.trans (add_le_add le_rfl ?_)⟩
    have ht := boundary_nonneg h μ.β P
    have he' : 256 * boundary h μ.β P ≤ errorScale μ P := by
      unfold errorScale
      have hbc : boundary h μ.β P ≤ (P.card : ℝ) * (uniformBounds μ).I₀ *
          (uniformBounds μ).J₀ := boundary_card hh P
      linarith
    calc
      _ ≤ 64 * (4 * Real.exp (-decayRate μ * w)) * boundary h μ.β P := by
        gcongr
        exact layer_decay μ hd'
      _ = 256 * boundary h μ.β P * Real.exp (-decayRate μ * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le
  obtain ⟨Y,hy,hz,hg,_⟩ := relative_state h μ.β hu hm hρ
  refine ⟨Y,hy,hz,hg,?_⟩
  have ht := variation_le_one hρ hg
  rw [variation,div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul] at ht
  apply ht.trans
  apply le_add_of_nonneg_of_le (mul_nonneg (by unfold p; positivity) (avoid_nonneg _ _ _ _))
  have hd := layer_decay μ (w := w) (j := 0)
    (by push_cast; linarith [(div_lt_one hr).mpr (not_le.mp hwr)])
  rw [pow_zero] at hd
  linarith [mul_le_mul_of_nonneg_right (errorScale_lower μ P) (Real.exp_pos (-decayRate μ*w)).le]

end Schatten
end Barrier

