import Barrier.LocalTwirl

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

open NormedSpace
variable {K L W T : Op A}

open TwoD.B
variable {d : Sites S} {P U : Finset S}


theorem average_left {Z : Alg d} (h : Supported d Pᶜ Z) (T : Alg d) :
    averageOut P (Z*T) = Z * averageOut P T := by
  induction P using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x P hx ih =>
    have ht := support_mono h (Finset.compl_subset_compl.mpr (Finset.subset_insert x P))
    rw [avg_insert hx,avg_insert hx,ih ht,twirl_left (support_iff_miss.mp h x (by simp))]

theorem average_right {Z : Alg d} (h : Supported d Pᶜ Z) (T : Alg d) :
    averageOut P (T*Z) = averageOut P T * Z := by
  have he := congrArg Matrix.conjTranspose (average_left (support_adj h) Tᴴ)
  rwa [avg_adj,conjTranspose_mul,conjTranspose_mul,avg_adj,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at he

def averageMap (d : Sites S) (P : Finset S) : Alg d →L[ℂ] Alg d :=
  LinearMap.toContinuousLinearMap
    { toFun := averageOut P
      map_add' := by
        intro X Y
        induction P using Finset.induction_on with
        | empty => simp [avg_empty]
        | @insert x P hx ih =>
          rw [avg_insert hx,avg_insert hx,avg_insert hx,ih]
          simp only [twirl,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intro c X
        change averageOut _ (c • X) = c • averageOut _ X
        induction P using Finset.induction_on with
        | empty => simp [avg_empty]
        | @insert x P hx ih =>
          rw [avg_insert hx,avg_insert hx,ih]
          simp only [twirl,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
          exact smul_comm _ _ _ }

theorem avg_apply (P : Finset S) (X : Alg d) : averageMap d P X = averageOut P X := rfl

theorem avg_herm (P : Finset S) {X : Alg d} (h : X.IsHermitian) :
    (averageOut P X).IsHermitian := by rw [IsHermitian,avg_adj,h.eq]

theorem avg_unit (P : Finset S) (X : Alg d) (hu : X ∈ unitary (Alg d)) :
    ‖averageOut P X‖ ≤ 1 := by
  have := config_ne d
  exact (avg_norm _ _).trans_eq (CStarRing.norm_of_mem_unitary hu)

theorem avg_close {X : Alg d} {ε : ℝ}
    (hx : ∀ x ∈ P, ∀ a b : Local d x, ‖bracket (unitAt d x a b) X‖ ≤ ε)
    (he : 0 ≤ ε) {n : ℕ} (hn : ∀ x ∈ P, d.dim x ≤ n) :
    ‖X - averageOut P X‖ ≤ (P.card : ℝ) * n^2 * ε := by
  apply (avg_dist _ _).trans
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x h => ?_
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hx x h i j
  apply hu.trans
  simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn x h) _) he

end Schatten
end Barrier

