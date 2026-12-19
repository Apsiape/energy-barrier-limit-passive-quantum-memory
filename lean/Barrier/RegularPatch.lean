import Barrier.RegularOrder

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

variable {U : Finset S}

theorem add_dust {m : ℕ} (hm : 1 < (m:ℝ)) {G W Y : Op A} {r : ℝ}
    (hg : ‖G‖ ≤ Real.exp r) (hw : sn m W ≤ Real.exp (4*r+1))
    (w : ℝ) :
    sn m (G*Y*G - G*(Y+dust r w • W)*G) ≤ Real.exp (-w) := by
  rw [sn_sub_symm hm,Matrix.mul_add,Matrix.add_mul,add_sub_cancel_left]
  exact dust_bound hm hg hw w

theorem sn_strict [Nonempty A] (hp : 0 < p) (h : IsStrictlyPositive X) :
    0 < sn p X :=
  lt_of_le_of_ne (nonneg _ _) (fun e => h.isUnit.ne_zero (zero_of_sn_zero hp e.symm))

theorem normalize_state [Nonempty A] {m : ℕ} (hm : 1 < (m:ℝ)) {X Y : Op A}
    (ht : IsStrictlyPositive X) (hy : sn m Y = 1) {ε : ℝ} (he : sn m (Y-X) ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ State ((c • X)^m) ∧
      traceNorm (Y^m - (c • X)^m) ≤ 2*m*ε := by
  have hp := zero_lt_one.trans hm
  have hq := sn_strict hp ht
  obtain ⟨hn,hb⟩ := sn_normalize hm hy hq
  have hs : 0 < m := by exact_mod_cast hp
  let Z := (sn m X)⁻¹ • X
  have hz : Z.PosSemidef := (ht.smul (inv_pos.mpr hq)).nonneg.posSemidef
  refine ⟨(sn m X)⁻¹,inv_pos.mpr hq,sn_state hs hz hn,?_⟩
  apply (power_trace_distance (X := Y) (Y := Z) hs hy.le hn.le).trans
  rw [mul_comm (2:ℝ) (m:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hp.le

/-- A dimension-independent regularization on the original far register.
The bound involves the retained region, never its complement. -/
theorem regular_patch {m : ℕ} (hm : 1 < (m:ℝ)) (hu : P ⊆ U)
    {Y G T : Alg d} (hy : Supported d Pᶜ Y) (hY : Y.PosSemidef) (hs : State ((G*Y*G)^m))
    (hg : Supported d U G) (ht : Supported d U T) (hG : G.IsHermitian) (hT : T.IsHermitian)
    (hi : G*T = 1) (hi' : T*G = 1)
    {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hn : ‖G‖ ≤ Real.exp r) (hn' : ‖T‖ ≤ Real.exp r)
    {n : ℕ} (hd : ∀ x ∈ U, d.dim x ≤ n) (ha : (n:ℝ)^U.card ≤ Real.exp r) :
    ∃ Z F : Alg d, Supported d Pᶜ Z ∧ IsStrictlyPositive Z ∧ Supported d Uᶜ F ∧
      F.IsHermitian ∧ IsStrictlyPositive (G*Z*G) ∧ State ((G*Z*G)^m) ∧
      traceNorm ((G*Y*G)^m - (G*Z*G)^m) ≤ 2*m*Real.exp (-w) ∧
      ‖-CFC.log (G*Z*G) - F‖ ≤ w+8*r+1 := by
  have := config_ne d
  have hp := zero_lt_one.trans hm
  have hb : (G*Y*G).PosSemidef := by
    simpa only [hG.eq] using hY.mul_mul_conjTranspose_same G
  have hx := sn_positive (by exact_mod_cast hp : 0 < m) hb hs
  have hl : sn m Y ≤ Real.exp r ^ 2 := by
    have he := sn_sandwich hm T (G*Y*G) hn'
    rwa [sandwich_back hi hi',hx,mul_one] at he
  obtain ⟨W,hW,hw',he,hb'⟩ := mix_faithful hm hY U hd
  have hv : sn m W ≤ Real.exp (4*r+1) := by
    apply hb'.trans
    rw [← pow_mul,mul_comm (2:ℕ),pow_mul]
    apply le_trans _ (exp_size (by positivity) ha hr)
    exact add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) le_rfl
  obtain ⟨hz,ht',hu'⟩ := dust_log hr hw hG hT hi hi' hn hn'
    (commute_outside hg hW) (commute_outside ht hW) hw' hY ha he
  obtain ⟨c,hc,hs',hd'⟩ := normalize_state hm ht' hx (add_dust hm hn hv w)
  rw [← Matrix.smul_mul,← Matrix.mul_smul] at hs' hd'
  refine ⟨c • (Y+dust r w • W),-CFC.log (c • W),support_scalar
    (support_add hy (support_scalar (support_mono hW (Finset.compl_subset_compl.mpr hu)) _)) _,
    hz.smul hc,exterior_log (support_scalar hW _),?_,?_,hs',hd',?_⟩
  · exact (show IsSelfAdjoint (CFC.log (c • W)) from cfc_predicate Real.log _).neg
  · rw [Matrix.mul_smul,Matrix.smul_mul]
    exact ht'.smul hc
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact hu' c hc

end Schatten
end Barrier

