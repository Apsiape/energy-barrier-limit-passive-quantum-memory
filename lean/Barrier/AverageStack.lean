import Barrier.PolarConnection
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {α : Type} [Fintype α] {B : Layout}

theorem average_family (d : Sites S) (P : Finset S) :
    ∃ (α : Type) (_ : Fintype α) (V : α → Alg d),
      (∀ i, Supported d P (V i)) ∧ ∀ X, averageOut P X = pull V X := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => one_support _ _,fun X => ?_⟩
    simp [avg_empty,pull]
  | @insert x P hx ih =>
    obtain ⟨α,hα,V,hv,he⟩ := ih
    refine ⟨(Local d x × Local d x) × α,inferInstance,
      fun a => V a.2 * twirlK d x a.1,fun a => ?_,fun X => ?_⟩
    · have hu : Supported d {x} (unitAt d x a.1.2 a.1.1) := local_unit_support _ _ _
      exact support_prod (support_mono (hv a.2) (Finset.subset_insert _ _))
        (support_mono (supported_scale hu _) (by simp))
    rw [avg_insert hx,he,twirl_pull]
    simp only [pull,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,mul_assoc]

abbrev ColumnSpace (d : Sites S) (α : Type) := Matrix (α × Config d) (Config d) ℂ

def stack (V : α → Alg d) : Alg d →L[ℂ] ColumnSpace d α :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Matrix.of fun i j => (X * V i.1) i.2 j
    map_add' := by intros; simp only [Matrix.add_mul]; rfl
    map_smul' := by intros; simp only [smul_mul_assoc]; rfl }

theorem stack_gram (V : α → Alg d) (X Y : Alg d) :
    (stack V X)ᴴ * stack V Y = pull V (Xᴴ * Y) := by
  have he (i) : (V i)ᴴ * (Xᴴ * Y) * V i = (X * V i)ᴴ * (Y * V i) := by
    rw [conjTranspose_mul]; simp only [mul_assoc]
  ext i j
  simp only [pull,he,Matrix.sum_apply]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

def column (P : Finset S) (X : Alg d) := Real.sqrt ‖averageOut P (Xᴴ * X)‖

theorem column_sq (P : Finset S) (X : Alg d) :
    column P X ^ 2 = ‖averageOut P (Xᴴ * X)‖ := Real.sq_sqrt (norm_nonneg _)

theorem column_nonneg (P : Finset S) (X : Alg d) : 0 ≤ column P X := Real.sqrt_nonneg _

theorem column_stack (P : Finset S) :
    ∃ (α : Type) (_ : Fintype α) (F : Alg d →L[ℂ] ColumnSpace d α),
      (∀ X Y, (F X)ᴴ * F Y = averageOut P (Xᴴ * Y)) ∧ ∀ X, column P X = ‖F X‖ := by
  obtain ⟨α,hα,V,hv,he⟩ := average_family d P
  refine ⟨α,hα,stack V,fun X Y => (stack_gram V X Y).trans (he _).symm,fun X => ?_⟩
  rw [column,he,← stack_gram,Matrix.l2_opNorm_conjTranspose_mul_self,
    ← pow_two,Real.sqrt_sq (norm_nonneg _)]

end Visible
end Barrier.Thermal

