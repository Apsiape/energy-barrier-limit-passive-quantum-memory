import Barrier.SiteAverage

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


theorem local_unit_support (x : S) (a b : Local d x) : Supported d {x} (unitAt d x a b) :=
  support_iff_miss.mpr fun y hy i j => unit_comm (Ne.symm (by simpa using hy)) a b i j

theorem unit_difference (x : S) (a b : Local d x) :
    ∃ V W : Alg d, Supported d {x} V ∧ V ∈ unitary (Alg d) ∧ Supported d {x} W ∧
      W ∈ unitary (Alg d) ∧ V-W = unitAt d x a b + unitAt d x a b := by
  let R := 1 - unitAt d x a a - unitAt d x a a
  let W := 1 - unitAt d x a a - unitAt d x b b + unitAt d x a b + unitAt d x b a
  have hi : Supported d {x} 1 := support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
  have hr : Supported d {x} R := supported_sub (supported_sub hi (local_unit_support _ _ _))
    (local_unit_support _ _ _)
  have hw : Supported d {x} W := support_add (support_add
    (supported_sub (supported_sub hi (local_unit_support _ _ _)) (local_unit_support _ _ _))
    (local_unit_support _ _ _)) (local_unit_support _ _ _)
  have hru : R ∈ unitary (Alg d) := by
    have he : Rᴴ = R := by simp [R, unit_adj]
    have ht : R * R = 1 := by
      simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, unit_mul,
        ite_true]
      abel
    constructor <;> rw [star_eq_conjTranspose, he, ht]
  have hwu : W ∈ unitary (Alg d) := by
    have he : Wᴴ = W := by simp [W,unit_adj]; abel
    have ht : W * W = 1 := by
      by_cases e : a = b
      · subst b
        rw [show W = 1 by unfold W; abel, Matrix.one_mul]
      simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, unit_mul, ite_true, ite_false, e, Ne.symm e]
      abel
    constructor <;> rw [star_eq_conjTranspose, he, ht]
  have hm : unitAt d x a a * W = unitAt d x a b := by
    by_cases e : a = b
    · subst b
      rw [show W = 1 by unfold W; abel, Matrix.mul_one]
    simp [W,Matrix.mul_sub,Matrix.mul_add,unit_mul,e]
  refine ⟨W,R*W,hw,hwu,support_prod hr hw,mul_mem hru hwu,?_⟩
  unfold R
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,hm]
  abel

theorem unit_influence {T : Alg d} {ε : ℝ} {x : S}
    (h : ∀ X : Alg d, Supported d {x} X → X ∈ unitary (Alg d) → ‖bracket X T‖ ≤ ε)
    (a b : Local d x) : ‖bracket (unitAt d x a b) T‖ ≤ ε := by
  obtain ⟨V,W,hv,hV,hw,hW,he⟩ := unit_difference x a b
  have hn := (norm_sub_le _ _).trans (add_le_add (h V hv hV) (h W hw hW))
  rw [show bracket V T - bracket W T =
      bracket (unitAt d x a b) T + bracket (unitAt d x a b) T by
    rw [show bracket V T - bracket W T = bracket (V-W) T by
      simp only [bracket,Matrix.mul_sub,Matrix.sub_mul]; abel,he]
    simp only [bracket,Matrix.mul_add,Matrix.add_mul]; abel,
    ← two_smul ℝ,norm_smul,Real.norm_ofNat] at hn
  linarith

end Schatten
end Barrier

