import Barrier.VariationMatch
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


theorem trace_product {f g k : ℂ → Op A} (hf : HasDerivAt f X 0)
    (hg : HasDerivAt g Y 0) (hk : HasDerivAt k T 0)
    (h₁ : f 0 = τ) (h₂ : g 0 = 1) (h₃ : k 0 = 1) :
    HasDerivAt (fun z : ℂ => trace (mpow τ (-z) * f z * g z * k z))
      (-reading τ (QIT.mlog τ) + trace X + reading τ Y + reading τ T) 0 := by
  have he := (((opposite (QIT.mlog τ)).mul hf).mul hg).mul hk
  simp only [Pi.mul_apply,h₁,h₂,h₃,neg_zero,flow_zero,Matrix.one_mul,Matrix.mul_one] at he
  have ht := (trCLM A).hasFDerivAt.comp_hasDerivAt _ he
  convert! ht using 1
  change _ = trace _
  rw [trace_add,trace_add,trace_add,Matrix.neg_mul,trace_neg,trace_mul_comm (QIT.mlog τ)]
  rfl

theorem match_local (P : Finset S) (H L : Alg d) : Supported d Pᶜ (matchSlope P H L) :=
  support_add (log_local (avg_support _ _)) (avg_support P _)

def variation (P : Finset S) (η H K L D : Alg d) (s u : ℝ) :=
  let V := sqr η (phase K s u)
  let τ := averageOut P V
  (-reading τ (QIT.mlog τ)) + 2*(s:ℂ)*reading η (QIT.mlog η-K) +
    reading V (matchSlope P H L) + reading V D

theorem companion_slope (h : Interaction d) (β : ℝ) (P R : Finset S)
    (hg : Supported d Pᶜ G) (hp : η.PosDef) (hh : H.PosDef) (s u : ℝ) :
    deriv (companion h β P R G η H s u) 0 =
      variation P η H (β • energy h) (leftSlope h β P R)
        (rightSlope (Schatten.inside h β Pᶜ) G s u) s u := by
  let K := β • energy h
  let J := Schatten.inside h β Pᶜ
  have hj : J.IsHermitian := energy_herm _ _
  have hr : Supported d Pᶜ (rightSlope J G s u) := right_local (inside_support _ _ _) hg s u
  have hd := trace_product (middle_slope hp P K s u)
    (match_slope P hh (left_slope h β P R) (left_zero h β P R))
    (right_slope hj G s u) (middle_zero hp P K s u)
    (match_zero hh _ (left_zero h β P R)) (right_zero _ _ _ _)
  unfold rightSlope at hr
  rw [model_trace h β P R hg]
  rw [hd.deriv,middle_trace (show K.IsHermitian from energy_herm _ _),localState,
    reading_avg (match_local _ _ _),reading_avg hr]
  rfl


end Barrier.Multi


