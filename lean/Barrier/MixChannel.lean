import Barrier.Depolarize

noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

variable {J : Type} [Fintype J]

def packChannel (K : J → Matrix S ι ℂ) (h : ∑ j, (K j)ᴴ * K j = 1) : Channel ι S where
  count := Fintype.card J
  K := K ∘ (Fintype.equivFin J).symm
  tp := (Fintype.sum_equiv (Fintype.equivFin J).symm _
    (fun i => (K i)ᴴ * K i) (fun _ => rfl)).trans h

theorem pack_act (K : J → Matrix S ι ℂ) (h : ∑ j, (K j)ᴴ * K j = 1) (X : Op ι) :
    (packChannel K h).act X = ∑ i, K i * X * (K i)ᴴ :=
  Fintype.sum_equiv (Fintype.equivFin J).symm _ _ (fun _ => rfl)

def mixK (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) : Option (ι × ι) → Op ι
  | none => Real.sqrt r • (1 : Op ι)
  | some p => Real.sqrt ((1-r)/2) • Matrix.single p.1 p.2 (1:ℂ)

theorem mix_iso (d : Fintype.card ι = 2) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∑ i, (mixK ι r i)ᴴ * mixK ι r i = 1 := by
  have h : 0 ≤ (1-r)/2 := by linarith
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [mixK,conjTranspose_smul,star_trivial,conjTranspose_one,conjTranspose_single,
    star_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hr,
    Real.mul_self_sqrt h,single_mul_single_same,one_mul]
  simp only [← Finset.smul_sum,Matrix.sum_single_one,Finset.sum_const,Finset.card_univ,d,two_smul]
  rw [smul_add,← add_smul,← add_smul,show r + ((1-r)/2 + (1-r)/2) = 1 by ring,one_smul]

theorem mix_act (d : Fintype.card ι = 2) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (X : Op ι) :
    (packChannel (mixK ι r) (mix_iso d hr hr')).act X =
      r • X + (1-r) • reset ι X := by
  have h : 0 ≤ (1-r)/2 := by linarith
  rw [pack_act,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [mixK,conjTranspose_smul,star_trivial,conjTranspose_one,conjTranspose_single,
    star_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hr,
    Real.mul_self_sqrt h,single_mul_mul_single,one_mul,mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  have he : (∑ j, ∑ i, Matrix.single i i (X j j)) = trace X • (1 : Op ι) := by
    simp_rw [show ∀ i j : ι, Matrix.single i i (X j j) =
      X j j • Matrix.single i i (1:ℂ) by intros; rw [Matrix.smul_single,smul_eq_mul,mul_one],
      ← Finset.smul_sum,Matrix.sum_single_one]
    exact Finset.sum_smul.symm
  rw [he,reset_apply,← Complex.coe_smul ((1-r)/2),← Complex.coe_smul (1-r),smul_smul,smul_smul]
  push_cast
  rw [div_eq_mul_inv,mul_assoc]

theorem depol_cptp (d : Fintype.card ι = 2) {t : ℝ} (ht : 0 ≤ t) :
    CPTP (NormedSpace.exp (t • depol ι)) := by
  have hr := (Real.exp_pos (-t)).le
  have hr' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact ⟨packChannel _ (mix_iso d hr hr'),fun X => (depol_exp d t X).trans (mix_act d hr hr' X).symm⟩

theorem depol_frozen (d : Fintype.card ι = 2) : Frozen (depol ι) := by
  intro t ht
  obtain ⟨c,hc⟩ := depol_cptp d ht
  exact ⟨c,fun ρ X => by rw [← hc]; exact depol_exp_dual d t ρ X⟩

theorem depol_moves (d : Fintype.card ι = 2) (t : ℝ) (ht : 0 < t) :
    homogeneous (depol ι) t 0 ≠ 1 := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card ι)
    |>.exists_pair_ne
  intro he
  let X : Op ι := Matrix.single i j 1
  have hx : trace X = 0 := by simp [X,hij]
  have ha := congrArg (fun M : SuperC ι => M X i j) he
  simp only [homogeneous,sub_zero,depol_exp d,reset_apply,hx,mul_zero,zero_smul,smul_zero,
    add_zero,one_apply_eq_self,Matrix.smul_apply] at ha
  have hh : Real.exp (-t) = 1 := by
    apply Complex.ofReal_injective
    simpa [X,Complex.real_smul] using ha
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)).ne hh

end Barrier.Example


