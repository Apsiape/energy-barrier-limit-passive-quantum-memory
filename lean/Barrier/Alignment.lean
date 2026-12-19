import Barrier.Cocycle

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

open scoped ComplexConjugate
variable {H F J : Op A} {ε : ℝ}

variable {V R D : Op A}


theorem adj_norm (X : Op A) : ‖Xᴴ‖ = ‖X‖ := norm_star X

theorem uv_close [Nonempty A] (ht : T ∈ unitary (Op A)) (hv : ‖T-V‖ ≤ ε) :
    ‖T*Vᴴ-1‖ ≤ ε := by
  have h : T * Tᴴ = 1 := ht.2
  rw [show T*Vᴴ-1 = T*(V-T)ᴴ by rw [conjTranspose_sub,Matrix.mul_sub,h]]
  apply (norm_mul_le _ _).trans
  rwa [CStarRing.norm_of_mem_unitary ht,one_mul,adj_norm,norm_sub_rev]

def adjust (L R V : Op A) := L - V*R*Vᴴ

theorem adjust_herm (hl : L.IsHermitian) (hr : R.IsHermitian) (V : Op A) :
    (adjust L R V).IsHermitian := hl.sub (isHermitian_mul_mul_conjTranspose V hr)

theorem adjust_norm (L R : Op A) (hv : ‖V‖ ≤ 1) :
    ‖adjust L R V‖ ≤ ‖L‖ + ‖R‖ := by
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl ((norm_mul_le _ _).trans ?_)
  rw [adj_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv))

theorem adjust_residual [Nonempty A] (hl : L.IsHermitian) (hr : R.IsHermitian)
    (ht : T ∈ unitary (Op A)) (hv : ‖V‖ ≤ 1) (he : ‖T-V‖ ≤ ε) (D : Op A) :
    ‖T*(L*V - V*R + D)ᴴ - adjust L R V‖ ≤ ε*(‖L‖+‖R‖) + ‖D‖ := by
  rw [show T*(L*V - V*R + D)ᴴ - adjust L R V =
      ((T*Vᴴ-1)*L - (T-V)*R*Vᴴ) + T*Dᴴ by
    simp only [adjust,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,hl.eq,hr.eq,
      Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]; abel]
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (uv_close ht he) (norm_nonneg _))) ?_)) ?_)
  · apply (norm_mul_le _ _).trans
    rw [adj_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  · apply (norm_mul_le _ _).trans
    rw [CStarRing.norm_of_mem_unitary ht,adj_norm,one_mul]

theorem avg_error (P : Finset S) (H K : Alg d) {T V : Alg d} (he : ‖T-V‖ ≤ ε) :
    ‖averageOut P (H*(T-V) - (T-V)*K)‖ ≤ ε*(‖H‖+‖K‖) := by
  rw [mul_add,mul_comm ε ‖H‖]
  exact (avg_norm _ _).trans ((norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))))

end Schatten
end Barrier

