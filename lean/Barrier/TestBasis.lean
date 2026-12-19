import Barrier.SwapSweep
import Barrier.DepolHS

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


theorem test_complete (F : Tests d) (x : S) (i j a b : Local d x) :
    ∑ k, F.F x k j i * F.F x k a b = if i = a ∧ j = b then 1 else 0 := by
  let U := Matrix.of (fun k (t : Local d x × Local d x) => F.F x k t.1 t.2)
  let V := Matrix.of (fun (t : Local d x × Local d x) k => F.F x k t.2 t.1)
  have he : U * V = 1 := by
    ext k l
    simpa only [U,V,Matrix.mul_apply,Matrix.one_apply,of_apply,Fintype.sum_prod_type,trace,
      diag_apply] using F.ortho x k l
  have ht : V * U = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ (by simp [Labels,Local,pow_two])).mp he
  simpa only [Matrix.mul_apply,V,U,of_apply,Matrix.one_apply,Prod.mk.injEq] using
    congrArg (fun X => X (i,j) (a,b)) ht

theorem unit_test (F : Tests d) (x : S) (i j : Local d x) :
    unitAt d x i j = ∑ k, F.F x k j i • letter F x k := by
  ext u v
  simp only [unitAt,letter,site,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mul_ite,mul_zero,← Finset.ite_sum_zero,test_complete,single_apply]

theorem test_entry (F : Tests d) (x : S) (k : Labels d x) (i j : Local d x) :
    ‖F.F x k i j‖ ≤ 1 := by
  have he : hsSq (F.F x k) = 1 := by
    rw [hsSq,(F.herm x k).eq,F.ortho,ite_eq_left rfl,Complex.one_re]
  rw [Example.hs_entries] at he
  have ha := Finset.single_le_sum (f := fun t => ‖F.F x k t j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  have hb := Finset.single_le_sum (f := fun t => ∑ r, ‖F.F x k r t‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [ha.trans (hb.trans_eq he)]

theorem sn_csmul (hp : 1 < p) (c : ℂ) (X : Op A) : sn p (c • X) = ‖c‖ * sn p X := by
  have h := Real.HolderConjugate.conjExponent hp
  have e (Y : Op A) : ‖trace (c • X * Y)‖ = ‖c‖ * ‖trace (X * Y)‖ := by
    rw [Matrix.smul_mul,trace_smul,norm_smul]
  apply le_antisymm
  · apply sn_lem hp
    intro Z hz
    rw [e]
    exact mul_le_mul_of_nonneg_left (trace_atom h X hz) (norm_nonneg _)
  obtain ⟨Y,hy,he⟩ := norm_witness h X
  rw [← he,← e]
  exact trace_atom h _ hy

theorem unit_cost (hp : 1 < p) (F : Tests d) (x : S) (i j : Local d x) (V W : Alg d) :
    sn p (bracket (unitAt d x i j) V * W) ≤
      ∑ k, sn p (bracket (letter F x k) V * W) := by
  rw [unit_test F,bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,Matrix.sum_mul]
  apply (sn_sum hp _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,Matrix.smul_mul,sn_csmul hp]
  exact mul_le_of_le_one_left (nonneg _ _) (test_entry _ _ _ _ _)

def testSquare (p : ℝ) (F : Tests d) (P : Finset S) (V W : Alg d) :=
  ∑ x ∈ P, ∑ k, sn p (bracket (letter F x k) V * W) ^ 2

theorem test_cost (hp : 1 < p) (F : Tests d) (V W : Alg d) (P : Finset S)
    {n : ℕ} (hn : ∀ x ∈ P, d.dim x ≤ n) :
    ∑ x ∈ P, localSum p x V W ≤
      (n : ℝ)^3 * Real.sqrt (P.card : ℝ) * Real.sqrt (testSquare p F P V W) := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  let u := fun x k => sn p (bracket (letter F x k) V * W)
  have hu (x : S) (hx : x ∈ P) : localSum p x V W ^ 2 ≤ (n : ℝ)^6 * ∑ k, u x k ^ 2 := by
    have he : localSum p x V W ≤ (d.dim x : ℝ)^2 * ∑ k, u x k := by
      have ht := Finset.sum_le_sum (s := Finset.univ) fun (i : Local d x) _ =>
        Finset.sum_le_sum (s := Finset.univ) fun (j : Local d x) _ => unit_cost hp F x i j V W
      simpa [Local,localSum,u,pow_two,mul_assoc] using ht
    have hc : (∑ k, u x k)^2 ≤ (d.dim x : ℝ)^2 * ∑ k, u x k ^ 2 := by
      simpa [Labels] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (u x)
    have hs : 0 ≤ localSum p x V W := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => nonneg _ _
    apply (pow_le_pow_left₀ hs he 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    rw [← mul_assoc,← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn x hx) _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ht : (∑ x ∈ P, localSum p x V W)^2 ≤
      (P.card : ℝ) * ∑ x ∈ P, localSum p x V W ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun x => localSum p x V W)
  have hg : 0 ≤ testSquare p F P V W := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x (hx : x ∈ P) => hu x hx)
    (Nat.cast_nonneg _)).trans
  rw [← Finset.mul_sum,mul_pow,mul_pow,Real.sq_sqrt hg,Real.sq_sqrt (Nat.cast_nonneg _)]
  change _ * (_ * testSquare p F P V W) ≤ _
  exact le_of_eq (by ring)

end Schatten
end Barrier

