import Barrier.MoveBlock

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


def Fee (X F : Finset S) (φ : Alg d →L[ℂ] ℂ) (c : ℝ) :=
  ∀ L R : Alg d, Supported d Xᶜ L → Supported d Fᶜ R → ‖φ (L*R)‖ ≤ c * ‖L‖ * ‖R‖

theorem Fee.move {x : S} (hx : x ∉ Y) (hf : x ∉ F) (hc : 0 ≤ c)
    (h : Fee (insert x Y) F φ c) (a : ℝ) (ha : (d.dim x:ℝ)^2 ≤ a) :
    Fee Y F φ (a*c) := by
  intro L R hL hR
  have he (i j : Local d x) : ‖φ (block x i j L * unitAt d x i j * R)‖ ≤ c*‖L‖ * ‖R‖ := by
    rw [Matrix.mul_assoc]
    have hu : Supported d Fᶜ (unitAt d x i j) :=
      support_mono (local_unit_support _ _ _) (by simpa using hf)
    apply (h _ _ (block_support hx hL i j) (support_prod hu hR)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (block_norm _ _ _ _) hc)
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_norm _ _ _)))
      (norm_nonneg _) (by positivity)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  conv_lhs => rw [← block_sum x L]
  simp only [Matrix.sum_mul,map_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
  apply hh.trans
  simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← sq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha hc) (norm_nonneg _)) (norm_nonneg _)

theorem Fee.reduce (hx : Disjoint X F) (h : Fee X F φ 1)
    {D : ℝ} (hd : ∀ x ∈ X, (d.dim x:ℝ)^2 ≤ Real.exp D) (hy : Y ⊆ X) :
    Fee Y F φ (Real.exp (((X \ Y).card:ℝ)*D)) := by
  suffices ∀ Z : Finset S, Z ⊆ X → Disjoint Z Y → Disjoint Z F →
      Fee (Z ∪ Y) F φ 1 → Fee Y F φ (Real.exp ((Z.card:ℝ)*D)) by
    exact this _ Finset.sdiff_subset Finset.sdiff_disjoint (hx.mono_left Finset.sdiff_subset)
      (by rwa [Finset.sdiff_union_of_subset hy])
  clear h
  intro Z
  induction Z using Finset.induction_on generalizing φ with
  | empty => simp
  | @insert x Z hz ih =>
    intro hz' hy' hf' hp
    rw [Finset.insert_subset_iff] at hz'
    rw [Finset.disjoint_insert_left] at hy' hf'
    rw [Finset.insert_union] at hp
    have hq := hp.move (by simp [hz,hy'.1]) hf'.1 zero_le_one _ (hd x hz'.1)
    have hm : Fee (Z ∪ Y) F (Real.exp (-D) • φ) 1 := by
      intro L R hL hR
      simp only [_root_.smul_apply,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      apply (mul_le_mul_of_nonneg_left (hq L R hL hR) (Real.exp_pos _).le).trans_eq
      rw [← mul_assoc,← mul_assoc,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    have hi := ih hz'.2 hy'.2 hf'.2 hm
    intro L R hL hR
    have hu := hi L R hL hR
    rw [_root_.smul_apply,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hu
    apply hu.trans_eq
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,Finset.card_insert_of_notMem hz,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm D]

end Propagation
end Barrier

