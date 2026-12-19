import Barrier.VariationZero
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


theorem linear_flow (X : Op A) (z : ℂ) :
    HasDerivAt (fun w : ℂ => flow X (z*w)) (z • X) 0 := by
  have he : HasDerivAt (flow X) (flow X (z*0) * X) (z*0) :=
    hasDerivAt_exp_smul_const X (z*0)
  simpa [Function.comp_def] using he.scomp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul z)

theorem flow_origin (X : Op A) : HasDerivAt (flow X) X 0 := by
  simpa using linear_flow X 1

theorem opposite (X : Op A) : HasDerivAt (fun z : ℂ => flow X (-z)) (-X) 0 := by
  simpa using linear_flow X (-1)

theorem adj_time (hh : H.IsHermitian) (s u : ℝ) :
    flow H (2*(s:ℂ)*(u*Complex.I)) = (phase H s u)ᴴ := by
  rw [Block.phase,flow_adj hh]
  simp [map_ofNat,mul_assoc]

def fullSlope (H G : Alg d) (s : ℝ) :=
  (2*(s:ℂ)) • H + (1-2*(s:ℂ)) • (H+G)

theorem right_slope (hh : H.IsHermitian) (G : Alg d) (s u : ℝ) :
    HasDerivAt (commonRight H G s u) (sqr (fullSlope H G s) (phase H s u)) 0 := by
  have he : commonRight H G s u = fun z =>
      (phase H s u)ᴴ * (flow H (2*(s:ℂ)*z) * flow (H+G) ((1-2*(s:ℂ))*z)) *
        phase H s u := by
    funext z
    rw [commonRight,mul_add,flow_add,adj_time hh,Matrix.mul_assoc (phase H s u)ᴴ]
  rw [he]
  have hd := (linear_flow H (2*s)).mul (linear_flow (H+G) (1-2*s))
  simp only [mul_zero,flow_zero,Matrix.mul_one,Matrix.one_mul] at hd
  exact (hd.const_mul _).mul_const _


end Barrier.Multi


