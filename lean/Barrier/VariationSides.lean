import Barrier.VariationFlow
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


def leftSlope (h : Interaction d) (β : ℝ) (P R : Finset S) :=
  Schatten.inside h β Rᶜ - Schatten.inside h β (Rᶜ ∩ Pᶜ)

def rightSlope (H G : Alg d) (s u : ℝ) :=
  sqr (fullSlope H G s) (phase H s u)

theorem left_slope (h : Interaction d) (β : ℝ) (P R : Finset S) :
    HasDerivAt (commonLeft h β P R) (leftSlope h β P R) 0 := by
  simpa only [commonLeft,leftSlope,neg_zero,flow_zero,Matrix.mul_one,Matrix.one_mul,sub_eq_add_neg]
    using! (flow_origin (Schatten.inside h β Rᶜ)).mul (opposite (Schatten.inside h β (Rᶜ ∩ Pᶜ)))

theorem left_local (h : Interaction d) (β : ℝ) (P R : Finset S) :
    Supported d Rᶜ (leftSlope h β P R) :=
  supported_sub (inside_support _ _ _) (support_mono (inside_support _ _ _) Finset.inter_subset_left)

theorem right_local (hh : Supported d P H) (hg : Supported d P G) (s u : ℝ) :
    Supported d P (rightSlope H G s u) := by
  have hu : Supported d P (phase H s u) := flow_support hh _
  have scale {X : Alg d} (h : Supported d P X) (v : ℂ) : Supported d P (v • X) :=
    support_iff_miss.mpr fun x hx i j => (support_iff_miss.mp h x hx i j).smul_left v
  have hk : Supported d P (fullSlope H G s) :=
    support_add (scale hh _) (scale (support_add hh hg) _)
  exact support_prod (support_prod (support_adj hu) hk) hu

theorem joint_slope (h : Interaction d) (β : ℝ) (P R : Finset S) (G : Alg d) (s u : ℝ) :
    HasDerivAt (joint h β P R G s u)
      (leftSlope h β P R + rightSlope (Schatten.inside h β Pᶜ) G s u) 0 := by
  have hh : (Schatten.inside h β Pᶜ).IsHermitian := energy_herm _ _
  have he := (left_slope h β P R).mul (right_slope hh G s u)
  rw [right_zero,left_zero,Matrix.one_mul,Matrix.mul_one] at he
  exact he


end Barrier.Multi


