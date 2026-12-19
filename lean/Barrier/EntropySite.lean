import Barrier.GrowthList
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

abbrev Rest (d : Sites S) (x : S) := {i : Config d // i x = ⟨0,d.pos x⟩}

def insertCfg (d : Sites S) (x : S) : (Rest d x × Local d x) ≃ Config d where
  toFun p := Function.update p.1.val x p.2
  invFun i := (⟨Function.update i x ⟨0,d.pos x⟩,by simp⟩,i x)
  left_inv := by
    rintro ⟨i,a⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · change Function.update (Function.update i.val x a) x ⟨0,d.pos x⟩ = i.val
      rw [Function.update_idem]
      exact (congrArg (Function.update i.val x) i.property.symm).trans (by simp)
    · simp
  right_inv := by
    intro i
    simp

theorem patch_one (x : S) (b : Local d x) (i : Config d) :
    patch {x} (fill d x b) i = Function.update i x b := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [patch,fill]
  · simp [patch,hy]

theorem twirl_entry (x : S) (H : Alg d) (i j : Config d) :
    twirl x H i j = (d.dim x:ℝ)⁻¹ •
      (if i x = j x then ∑ b, H (Function.update i x b) (Function.update j x b) else 0) := by
  have he (p : Config d) (a : Local d x) : matchOn {x} p (fill d x a) ↔ p x = a := by
    simp [matchOn,fill]
  rw [twirl,Matrix.smul_apply]
  simp only [Matrix.sum_apply,unit_mask,mul_mask_apply,mask_mul_apply,he,patch_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : i x = j x <;> simp [h]

theorem split_twirl (x : S) (H : Alg d) :
    let e := insertCfg d x
    (twirl x H).submatrix e e = (Fintype.card (Local d x) : ℝ)⁻¹ •
      (QIT.ptrR (H.submatrix e e) ⊗ₖ (1 : Op (Local d x))) := by
  intro e
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [submatrix_apply,twirl_entry,Matrix.smul_apply,kronecker_apply,Matrix.one_apply,
    QIT.ptrR,of_apply,e,insertCfg,Equiv.coe_fn_mk,Function.update_self,Function.update_idem]
  by_cases h : a = b <;> simp [h,Local]


end Barrier.Multi


