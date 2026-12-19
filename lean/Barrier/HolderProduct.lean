import Barrier.HolderStrip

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


variable {r : ℝ}

theorem sn_product_aux (hr : 1 < r) (hp : 0 < p) (hq : 0 < q)
    (he : r/p + r/q = 1) (X Y : Op A) :
    sn r (X*Y) ≤ sn p X * sn q Y := by
  have hr0 := zero_lt_one.trans hr
  have ht : 0 < r/p := by positivity
  have ht' : r/p < 1 := by linarith [show 0 < r/q by positivity]
  obtain ⟨U,hu,hx⟩ := normalize hp X
  obtain ⟨V,hv,hy⟩ := normalize hq Y
  have hb := atom_product hr hp hq ht ht' (by field_simp)
    (by rw [show 1-r/p = r/q by linarith]; field_simp) hu hv
  conv_lhs => rw [hx,hy,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sn_smul hr,
    abs_of_nonneg (mul_nonneg (nonneg _ _) (nonneg _ _))]
  exact mul_le_of_le_one_right (mul_nonneg (nonneg _ _) (nonneg _ _)) hb

theorem sn_product (hr : 1 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (he : r/p + r/q = 1) (X Y : Op A) :
    sn r (X*Y) ≤ sn p X * sn q Y := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    have ha : 1 < p := (div_lt_one hp).mp (by linarith [one_div_pos.mpr hq])
    have hb : 1 < q := (div_lt_one hq).mp (by linarith [one_div_pos.mpr hp])
    have hc : p.HolderConjugate q := by
      rw [one_div,one_div] at he
      exact Real.holderConjugate_iff.mpr ⟨ha,he⟩
    rw [sn_one]
    obtain ⟨U,hu,ht⟩ := (traceNorm_dual (X*Y)).1
    rw [ht,Matrix.mul_assoc]
    apply (Complex.re_le_norm _).trans
    apply (trace_holder hc _ _).trans
    exact mul_le_mul_of_nonneg_left ((sn_mul_right hb _ _).trans
      (mul_le_of_le_one_right (nonneg _ _) hu)) (nonneg _ _)
  exact sn_product_aux hr hp hq he X Y

theorem triangle (hp : 1 ≤ p) (X Y : Op A) : sn p (X+Y) ≤ sn p X + sn p Y := by
  rcases hp.eq_or_lt with hp|hp
  · subst p
    simp only [sn_one]
    obtain ⟨U,hu,ht⟩ := (traceNorm_dual (X+Y)).1
    rw [ht,Matrix.add_mul,trace_add,Complex.add_re]
    exact add_le_add ((traceNorm_dual X).2 ⟨U,hu,rfl⟩) ((traceNorm_dual Y).2 ⟨U,hu,rfl⟩)
  exact sn_add hp X Y

theorem sn_adj (hp : 1 < p) (X : Op A) : sn p Xᴴ = sn p X := by
  have hl (T : Op A) : sn p Tᴴ ≤ sn p T := by
    obtain ⟨U,hu,he⟩ := normalize (zero_lt_one.trans hp) T
    have hv : Atom p Uᴴ := by
      obtain ⟨L,R,a,hl,hr,ha,hs,hu⟩ := hu
      refine ⟨Rᴴ,Lᴴ,a,by rwa [Matrix.l2_opNorm_conjTranspose],
        by rwa [Matrix.l2_opNorm_conjTranspose],ha,hs,?_⟩
      rw [hu,conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,show (realDiag a)ᴴ = realDiag a by
        ext i j; by_cases hi : i = j <;> simp [realDiag,hi,Ne.symm]]
    conv_lhs => rw [he,conjTranspose_smul,star_trivial,sn_smul hp,abs_of_nonneg (nonneg _ _)]
    exact mul_le_of_le_one_right (nonneg _ _) (atom_bound hp hv)
  exact le_antisymm (hl X) (by simpa using hl Xᴴ)

end Schatten
end Barrier

