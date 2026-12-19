import Barrier.FaithfulMix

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


theorem sn_sandwich (hp : 1 < p) (G Y : Op A) {a : ℝ} (ha : ‖G‖ ≤ a) :
    sn p (G*Y*G) ≤ a^2 * sn p Y := by
  have hn := (norm_nonneg _).trans ha
  apply (sn_mul_right hp _ _).trans
  rw [pow_two,mul_assoc,mul_comm a (a * sn p Y)]
  exact mul_le_mul ((sn_mul_left hp _ _).trans
    (mul_le_mul_of_nonneg_right ha (nonneg _ _))) ha (norm_nonneg _) (mul_nonneg hn (nonneg _ _))

theorem sn_positive {m : ℕ} (hm : 0 < m) (hx : X.PosSemidef) (hs : State (X^m)) :
    sn m X = 1 := by
  have hp : 0 < (m:ℝ) := by positivity
  apply (Real.rpow_left_inj (nonneg _ _) zero_le_one hp.ne').mp
  rw [sn_trace_pos hp hx,pp_nat hx,hs.2,Complex.one_re,Real.one_rpow]

theorem sn_state {m : ℕ} (hm : 0 < m) (hx : X.PosSemidef) (hs : sn m X = 1) :
    State (X^m) := by
  have hp : 0 < (m:ℝ) := by positivity
  have ht := sn_trace_pos hp hx
  rw [pp_nat hx,hs,Real.one_rpow] at ht
  exact ⟨hx.pow m,Complex.ext ht.symm (Complex.nonneg_iff.mp (hx.pow m).trace_nonneg).2.symm⟩

theorem sandwich_back {G T : Op A} (hg : G*T = 1) (ht : T*G = 1) (Y : Op A) :
    T*(G*Y*G)*T = Y := by
  simp only [Matrix.mul_assoc,hg,Matrix.mul_one]
  rw [← Matrix.mul_assoc,ht,Matrix.one_mul]

theorem exp_square (r : ℝ) : Real.exp r ^ 2 = Real.exp (2*r) := by
  rw [two_mul,Real.exp_add,pow_two]

theorem exp_size {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ Real.exp r) (hr : 0 ≤ r) :
    a^2 * Real.exp r ^ 2 + 1 ≤ Real.exp (4*r+1) := by
  calc
    _ ≤ Real.exp r ^ 2 * Real.exp r ^ 2 + 1 := by gcongr
    _ = Real.exp (4*r) + 1 := by rw [exp_square,← Real.exp_add]; ring_nf
    _ ≤ Real.exp (4*r+1) := by
      rw [Real.exp_add]
      nlinarith [Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 4*r),Real.add_one_le_exp 1]

def dust (r w : ℝ) := Real.exp (-(w+6*r+1))

theorem dust_bound (hp : 1 < p) {G W : Op A} {r : ℝ}
    (hg : ‖G‖ ≤ Real.exp r) (hw : sn p W ≤ Real.exp (4*r+1)) (w : ℝ) :
    sn p (G*(dust r w • W)*G) ≤ Real.exp (-w) := by
  rw [Matrix.mul_smul,Matrix.smul_mul,sn_smul hp,dust,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ((sn_sandwich hp _ _ hg).trans
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _))) (Real.exp_pos _).le).trans_eq
  rw [exp_square,← Real.exp_add,← Real.exp_add]
  ring_nf

end Schatten
end Barrier

