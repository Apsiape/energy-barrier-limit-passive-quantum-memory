import Barrier.VariationReading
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


theorem matching_identity (P : Finset S) (V H L D : Alg d) :
    reading V (matchSlope P H L) + reading V D =
      reading V (QIT.mlog (averageOut P H) - QIT.mlog H) +
      reading V (L+D) + reading V (lossTest P H (L-QIT.mlog H)) := by
  simp only [matchSlope,lossTest,reading_add,reading_sub]
  abel

theorem variation_lower (hη : State η) (hp : η.PosDef) (hh : H.PosDef)
    (hk : W.IsHermitian) (hξ : QIT.mlog ξ = W + G)
    (hs : ‖rightSlope W G s u - (L+D₁)‖ ≤ 1) (P : Finset S) :
    -(1-2*s)*QIT.relEnt η ξ - 1 +
        (reading (sqr η (phase W s u)) (lossTest P H (L-QIT.mlog H))).re ≤
      (variation P η H W L D₁ s u).re := by
  let U := phase W s u
  let V := sqr η U
  have hu : U ∈ unitary (Alg d) := phase_unit hk s u
  have hv : State V := sqr_state hη hu
  have hv' : V.PosDef := hp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    (isUnit_iff_exists.mpr ⟨Uᴴ,hu.2,hu.1⟩))
  have he := entropy_local P hv' hh
  rw [entropy_rotate hu hp] at he
  have hb : (reading V (rightSlope W G s u - (L+D₁))).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((hv.trace_test _).trans hs)
  rw [reading_sub,Complex.sub_re] at hb
  have hd := charge_id hk hξ η s u
  unfold variation
  dsimp only
  rw [add_assoc _ (reading _ (matchSlope _ _ _)),matching_identity]
  simp only [Complex.add_re,Complex.neg_re]
  dsimp only [V,U] at he hb hd
  linarith only [he,hb,hd]


end Barrier.Multi


