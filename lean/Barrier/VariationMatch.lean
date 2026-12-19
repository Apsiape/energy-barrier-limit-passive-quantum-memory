import Barrier.VariationMiddle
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

variable {β : ℝ}


theorem back_power (ρ : Op A) :
    HasDerivAt (fun z => mpow ρ (z-1)) (QIT.mlog ρ * mpow ρ (-1)) 0 := by
  simp only [sub_eq_add_neg,mpow_add]
  exact (flow_origin (QIT.mlog ρ)).mul_const _

theorem front_power (hh : H.PosDef) {f : ℂ → Alg d} (hf : HasDerivAt f L 0)
    (ho : f 0 = 1) : HasDerivAt (fun z => mpow H (1-z)*f z)
      (H*(L-QIT.mlog H)) 0 := by
  have ht : HasDerivAt (fun z : ℂ => mpow H (1-z)) (-(H*QIT.mlog H)) 0 := by
    simpa only [neg_one_mul,sub_eq_add_neg,neg_smul,one_smul] using scaled_power hh (-1)
  have he := ht.mul hf
  rw [ho,Matrix.mul_one,sub_zero,mpow_one hh,add_comm,← sub_eq_add_neg,← Matrix.mul_sub] at he
  exact he

def matchSlope (P : Finset S) (H L : Alg d) :=
  QIT.mlog (averageOut P H) + transfer P H (L - QIT.mlog H) 0

theorem match_slope (P : Finset S) (hh : H.PosDef) {f : ℂ → Alg d} (hf : HasDerivAt f L 0)
    (ho : f 0 = 1) :
    HasDerivAt (matchLeft P H f) (matchSlope P H L) 0 := by
  have ht := (averageMap d P).hasFDerivAt.comp_hasDerivAt _ (front_power hh hf ho)
  have he := (back_power (averageOut P H)).mul ht
  have hi := mpow_inv (averageOut P H) 1
  rw [mpow_one (avg_positive P hh)] at hi
  simp only [Function.comp_apply,sub_zero,mpow_one hh,ho,Matrix.mul_one,avg_apply,
    Matrix.mul_assoc (QIT.mlog _),hi,zero_sub] at he
  rw [matchSlope,transfer_eq,Complex.ofReal_zero,zero_mul,zero_sub,sub_zero,mpow_one hh]
  exact he


end Barrier.Multi


