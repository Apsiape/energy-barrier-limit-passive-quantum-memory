import Barrier.SpatialTruncation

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


theorem pinch_order {I : Type} [Fintype I] {M : Op A} (hm : M.PosSemidef)
    (Z : I → Op A) (hz : ∑ i, Z i = 1) :
    M ≤ (Fintype.card I : ℝ) • ∑ i, Z i * M * (Z i)ᴴ := by
  have hs : 0 ≤ ∑ i, ∑ j, (Z i-Z j) * M * (Z i-Z j)ᴴ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (hm.mul_mul_conjTranspose_same _).nonneg
  have adj : ∑ i, (Z i)ᴴ = 1 := by rw [← conjTranspose_sum,hz,conjTranspose_one]
  have he (i : I) : (∑ j, (Z i-Z j) * M * (Z i-Z j)ᴴ) =
      (Fintype.card I : ℝ) • (Z i * M * (Z i)ᴴ) -
      M * (Z i)ᴴ - (Z i * M - ∑ j, Z j * M * (Z j)ᴴ) := by
    simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,← Matrix.sum_mul,← Matrix.mul_sum,hz,adj,
      Matrix.one_mul,Matrix.mul_one,Nat.cast_smul_eq_nsmul]
  simp only [he,Finset.sum_sub_distrib,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    hz,adj,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ] at hs
  rw [Nat.cast_smul_eq_nsmul]
  rw [Nat.cast_smul_eq_nsmul] at hs
  have ht := sub_nonneg.mp hs
  rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le] at ht
  have hl := ht
  have hk := smul_le_smul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),
    one_smul] using hk

def mixSite (x : S) (Y : Alg d) : Alg d :=
  ∑ a, ∑ b, unitAt d x a b * Y * unitAt d x b a

theorem mix_pos {Y : Alg d} (hy : Y.PosSemidef) (x : S) (a b : Local d x) :
    (unitAt d x a b * Y * unitAt d x b a).PosSemidef := by
  simpa only [unit_adj] using hy.mul_mul_conjTranspose_same (unitAt d x a b)

theorem mixSite_pos {Y : Alg d} (hy : Y.PosSemidef) (x : S) :
    (mixSite x Y).PosSemidef :=
  posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => mix_pos hy x a b

theorem mixSite_order {Y : Alg d} (hy : Y.PosSemidef) (x : S) :
    Y ≤ (d.dim x : ℝ) • mixSite x Y := by
  have hs := pinch_order hy (fun a => unitAt d x a a) (unit_sum d x)
  simp only [unit_adj,Local,Fintype.card_fin] at hs
  exact hs.trans (smul_le_smul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => Finset.single_le_sum
      (f := fun b => unitAt d x a b * Y * unitAt d x b a)
      (fun b _ => (mix_pos hy x a b).nonneg) (Finset.mem_univ a)) (Nat.cast_nonneg _))

theorem mixSite_cost (hp : 1 < p) (x : S) (Y : Alg d) :
    sn p (mixSite x Y) ≤ (d.dim x : ℝ)^2 * sn p Y := by
  have he (a b : Local d x) :
      sn p (unitAt d x a b * Y * unitAt d x b a) ≤ sn p Y := by
    apply (sn_mul_right hp _ _).trans
    apply (mul_le_of_le_one_right (nonneg _ _) (unit_norm _ _ _)).trans
    exact (sn_mul_left hp _ _).trans (mul_le_of_le_one_left (nonneg _ _) (unit_norm _ _ _))
  apply (sn_sum hp _ _).trans
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    (sn_sum hp Finset.univ (fun b => unitAt d x a b * Y * unitAt d x b a)).trans
      (Finset.sum_le_sum fun b _ => he a b)
  simpa [Local,pow_two,mul_assoc] using ht

end Schatten
end Barrier

