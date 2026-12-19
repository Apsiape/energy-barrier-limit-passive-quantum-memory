import Barrier.WordDerivative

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


theorem cost_fence {f g : ℝ → Alg d} {b b' : ℝ → ℝ} (ht : 0 ≤ t)
    (hd : ∀ x, HasDerivAt f (-Complex.I • g x) x)
    (hb : ∀ x, HasDerivAt b (b' x) x)
    (hi : Cost X F M (f 0) (b 0))
    (hg : ∀ x ∈ Icc (0:ℝ) t, Cost X F M (g x) (b' x)) :
    Cost X F M (f t) (b t) := by
  intro φ hφ
  have hd' (x : ℝ) : HasDerivAt (fun y => φ (f y)) (-Complex.I * φ (g x)) x := by
    have he := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hd x)
    change HasDerivAt _ (φ (-Complex.I • g x)) x at he
    rw [map_smul,smul_eq_mul] at he
    exact he
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hd' x).continuousAt.continuousWithinAt)
    (fun x _ => (hd' x).hasDerivWithinAt) (hi φ hφ) hb _ (show t ∈ Icc (0:ℝ) t from ⟨ht,le_rfl⟩)
  intro x hx
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact hg x ⟨hx.1,hx.2.le⟩ φ hφ

theorem backward_deriv (H : Op A) (t u : ℝ) :
    HasDerivAt (fun x => travel H (t-x)) (Complex.I • (travel H (t-u)*H)) u := by
  simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using!
    (travel_right H (t-u)).scomp u ((hasDerivAt_id' u).const_sub t)

theorem source_deriv (H : Op A) {K : Op A} (hk : K.IsHermitian) (U R O P : Op A) (t u : ℝ) :
    HasDerivAt (fun x => P * travel H (t-x) *
      error (travel H x * U) (travel K x * R) O)
      (-Complex.I • (P * travel H (t-u) *
        source H K (travel H u * U) (travel K u * R) O)) u := by
  convert! ((backward_deriv H t u).const_mul P).mul (error_deriv H hk U R O u) using 1
  simp only [Matrix.mul_add,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,
    neg_smul,Matrix.mul_neg,smul_add]
  abel

end Propagation
end Barrier

