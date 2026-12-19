import Barrier.PatchPinch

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


theorem mix_miss (x : S) (Y : Alg d) : Miss x (mixSite x Y) := by
  intro c f
  show _ * _ = _ * _
  have left (a b : Local d x) :
      unitAt d x a b * Y * unitAt d x b a * unitAt d x c f =
      if a = c then unitAt d x a b * Y * unitAt d x b f else 0 := by
    rw [Matrix.mul_assoc _ (unitAt d x b a),unit_mul]
    split <;> simp
  have right (a b : Local d x) :
      unitAt d x c f * (unitAt d x a b * Y * unitAt d x b a) =
      if f = a then unitAt d x c b * Y * unitAt d x b a else 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,unit_mul]
    split <;> simp
  simp only [mixSite,Matrix.sum_mul,Matrix.mul_sum,left,right,← Finset.ite_sum_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem mix_preserve {x y : S} (he : y ≠ x) {Y : Alg d} (hy : Miss y Y) :
    Miss y (mixSite x Y) := by
  intro a b
  show _ * _ = _ * _
  simp only [mixSite,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    (((unit_comm he.symm _ _ a b).mul_left (hy a b)).mul_left (unit_comm he.symm _ _ a b)).eq

/-- The cost is independent of the dimension of the far register. -/
theorem mix_exterior (hp : 1 < p) {Y : Alg d} (hy : Y.PosSemidef)
    {n : ℕ} (U : Finset S) (hn : ∀ x ∈ U, d.dim x ≤ n) :
    ∃ Z : Alg d, Supported d Uᶜ Z ∧ Z.PosSemidef ∧ Y ≤ ((n:ℝ)^U.card) • Z ∧
      sn p Z ≤ ((n:ℝ)^2)^U.card * sn p Y := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨Y,support_iff_miss.mpr ?_,hy,by simp,by simp⟩
    simp
  | @insert x U hx ih =>
    obtain ⟨Z,hz,hs,he,ht⟩ := ih fun y hy => hn y (Finset.mem_insert_of_mem hy)
    have hk : (d.dim x:ℝ) ≤ n := by exact_mod_cast hn x (Finset.mem_insert_self _ _)
    have ho := mixSite_pos hs x
    rw [Finset.card_insert_of_notMem hx,pow_succ,pow_succ]
    refine ⟨mixSite x Z,support_iff_miss.mpr ?_,ho,?_,?_⟩
    · intro y hy
      have hm : y ∈ insert x U := by simpa only [Finset.mem_compl,not_not] using hy
      rcases Finset.mem_insert.mp hm with rfl|hg
      · exact mix_miss _ _
      exact mix_preserve (x := x) (y := y) (fun e => hx (e ▸ hg))
        (support_iff_miss.mp hz y (by simpa))
    · rw [← smul_smul]
      exact he.trans (smul_le_smul_of_nonneg_left
        ((mixSite_order hs x).trans (smul_le_smul_of_nonneg_right hk ho.nonneg))
        (by positivity))
    · apply (mixSite_cost hp _ _).trans
      rw [mul_comm (((n:ℝ)^2) ^ U.card),mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _) ht
        (nonneg _ _) (by positivity)

end Schatten
end Barrier

