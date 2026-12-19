import Barrier.SchattenTensor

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


set_option maxHeartbeats 900000
def positivePower (X : Op A) (s : ℝ) := cfc (fun x : ℝ => x ^ s) X

theorem pp_nonneg (h : X.PosSemidef) {s : ℝ} (_hs : 0 ≤ s) :
    (positivePower X s).PosSemidef := by
  exact (cfc_nonneg (fun _ hx => Real.rpow_nonneg (spectrum_nonneg_of_nonneg h.nonneg hx) s)).posSemidef

theorem pp_mul (h : X.PosSemidef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    positivePower (positivePower X s) t = positivePower X (s*t) := by
  have hc (a : ℝ) (ha : 0 ≤ a) : Continuous (fun x : ℝ => x^a) :=
    continuous_id.rpow_const (fun _ => Or.inr ha)
  unfold positivePower
  refine (cfc_comp' _ _ _ (hc _ ht).continuousOn (hc _ hs).continuousOn h.isHermitian).symm.trans ?_
  exact cfc_congr fun _ hx => (Real.rpow_mul (spectrum_nonneg_of_nonneg h.nonneg hx) _ _).symm

theorem pp_one (h : X.PosSemidef) : positivePower X 1 = X := by
  simp only [positivePower,Real.rpow_one]
  exact cfc_id ℝ X h.isHermitian

theorem sn_trace (hp : 0 < p) (X : Op A) :
    sn p X ^ p = (trace (positivePower (CFC.sqrt (Xᴴ*X)) p)).re := by
  rw [sn_pow hp,positivePower,Houghton.trace_cfc (CFC.sqrt_nonneg (Xᴴ*X)).posSemidef.isHermitian (fun x : ℝ => x ^ p),
    Complex.re_sum]
  rfl

theorem sn_trace_pos (hp : 0 < p) (h : X.PosSemidef) :
    sn p X ^ p = (trace (positivePower X p)).re := by
  rw [sn_trace hp,h.isHermitian.eq,CFC.sqrt_mul_self X h.nonneg]

theorem sn_one (X : Op A) : sn 1 X = traceNorm X := by
  have hh := sn_trace zero_lt_one X
  rwa [Real.rpow_one,pp_one (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef,← traceNorm_root X] at hh

theorem sn_root (hp : 0 < p) (h : State X) : sn p (positivePower X (1/p)) = 1 := by
  have hs : 0 ≤ 1/p := by positivity
  apply (Real.rpow_left_inj (nonneg _ _) zero_le_one hp.ne').mp
  rw [sn_trace_pos hp (pp_nonneg h.1 hs),pp_mul h.1 hs hp.le,one_div,
    inv_mul_cancel₀ hp.ne',pp_one h.1,h.2,Complex.one_re,Real.one_rpow]

theorem contract_state (hp : 1 < p) (X : Op (A × B)) {ρ : Op B} (h : State ρ) :
    sn p (contract X (positivePower ρ (1-1/p))) ≤ sn p X := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have he : 1-1/p = 1/Real.conjExponent p := by
    rw [one_div,one_div]
    linarith [hpq.inv_add_inv_eq_one]
  rw [he]
  apply (contract_bound hpq _ _).trans_eq
  rw [sn_root hpq.symm.pos h,mul_one]

theorem pp_add (h : X.PosSemidef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    positivePower X s * positivePower X t = positivePower X (s+t) := by
  unfold positivePower
  refine (cfc_mul (fun x : ℝ => x^s) (fun x : ℝ => x^t) X
    (Houghton.spec_continuousOn _ _) (Houghton.spec_continuousOn _ _)).symm.trans ?_
  apply cfc_congr
  intro x hx
  have hn := spectrum_nonneg_of_nonneg h.nonneg hx
  exact (Real.rpow_add_of_nonneg hn hs ht).symm

end Schatten
end Barrier

