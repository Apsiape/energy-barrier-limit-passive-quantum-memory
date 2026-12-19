import Barrier.AvoidMinimum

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

variable {m : ℕ}

theorem pp_nat (h : X.PosSemidef) (m : ℕ) : positivePower X m = X^m := by
  simp only [positivePower,Real.rpow_natCast]
  exact cfc_pow_id (R := ℝ) X m h.isHermitian

theorem gram_even {X : Op A} (hm : 0 < m) :
    (trace ((Xᴴ*X)^m)).re = sn (2*m) X ^ (2*(m : ℝ)) := by
  rw [sn_trace (by positivity : 0 < 2*(m : ℝ)),
    show (2:ℝ)*m = ↑(2*m : ℕ) by push_cast; rfl,
    pp_nat (CFC.sqrt_nonneg (Xᴴ*X)).posSemidef,pow_mul,pow_two,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg]

theorem gram_state (hm : 0 < m) (hx : sn (2*m) X = 1) : State ((Xᴴ*X)^m) := by
  have ht := (posSemidef_conjTranspose_mul_self X).pow m
  refine ⟨ht,Complex.ext ?_ ?_⟩
  · rw [gram_even hm,hx,Real.one_rpow,Complex.one_re]
  exact (Complex.nonneg_iff.mp ht.trace_nonneg).2.symm

theorem gram_root (h : X.PosSemidef) (hm : 0 < m) :
    let Y := positivePower X (1/(2*m))
    (Yᴴ*Y)^m = X := by
  let p : ℝ := 2*m
  have hp : 0 < p := by unfold p; positivity
  let Y := positivePower X (1/p)
  have hy := pp_nonneg h (one_div_pos.mpr hp).le
  change (Yᴴ*Y)^m = X
  rw [show Yᴴ = Y from hy.isHermitian.eq,← pow_two,← pow_mul,
    ← pp_nat hy,pp_mul h (one_div_pos.mpr hp).le (Nat.cast_nonneg _)]
  rw [show ((2*m : ℕ) : ℝ) = p by unfold p; push_cast; rfl,one_div,inv_mul_cancel₀ hp.ne',
    pp_one h]

theorem compare_gram (hm : 0 < m) (hx : sn (2*m) X = 1) (hy : State Y) :
    traceNorm (Y - (Xᴴ*X)^m) ≤
      2*m * sn (2*m) (positivePower Y (1/(2*m))-X) := by
  have hp : 0 < 2*(m : ℝ) := by positivity
  have he := gram_trace_distance hm (sn_root hp hy).le hx.le
  rwa [gram_root hy.1 hm] at he

/-- A nonzero approximant can be normalized at a cost of at most twice its error. -/
theorem sn_normalize (hp : 1 < p) (hx : sn p X = 1) (hy : 0 < sn p Y) :
    sn p ((sn p Y)⁻¹ • Y) = 1 ∧ sn p (X - (sn p Y)⁻¹ • Y) ≤ 2*sn p (X-Y) := by
  constructor
  · rw [sn_smul hp,abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']
  · have hl : |sn p Y - 1| ≤ sn p (X-Y) := by
      rw [← hx]
      exact abs_sub_le_iff.mpr ⟨(sn_sub_le hp Y X).trans_eq (sn_sub_symm hp Y X),sn_sub_le hp _ _⟩
    rw [show X - (sn p Y)⁻¹ • Y = X-Y + (1 - (sn p Y)⁻¹) • Y by
      rw [sub_smul,one_smul]; abel,two_mul]
    apply (sn_add hp _ _).trans
    rw [sn_smul hp]
    apply add_le_add le_rfl
    have he : |1-(sn p Y)⁻¹| * sn p Y = |sn p Y - 1| := by
      calc
        _ = |(1-(sn p Y)⁻¹)*sn p Y| := by rw [abs_mul,abs_of_pos hy]
        _ = _ := by rw [sub_mul,one_mul,inv_mul_cancel₀ hy.ne']
    exact he.le.trans hl

end Schatten
end Barrier

