import Barrier.FarChannel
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

theorem sqrt_power (hx : X.PosSemidef) : CFC.sqrt X = positivePower X (1/2) := by
  rw [CFC.sqrt_eq_real_sqrt _ hx.nonneg,
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  exact cfc_congr fun _ _ => Real.sqrt_eq_rpow _

theorem score_square (hp : 0 < p) (hx : X.PosSemidef) :
    sn p (CFC.sqrt X)^2 = sn (p/2) X := by
  have h : 0 < p/2 := by positivity
  apply (Real.rpow_left_inj (sq_nonneg _) (Schatten.nonneg _ _) h.ne').mp
  let y := sn p (CFC.sqrt X)
  calc
    _ = y ^ ((↑(2:ℕ):ℝ)*(p/2)) := (Real.rpow_natCast_mul (Schatten.nonneg p (CFC.sqrt X)) 2 (p/2)).symm
    _ = y ^ p := by rw [show (↑(2:ℕ):ℝ)*(p/2) = p by push_cast; ring]
    _ = _ := by
      unfold y
      rw [sn_trace_pos hp (CFC.sqrt_nonneg X).posSemidef,sn_trace_pos h hx,
        sqrt_power hx,pp_mul hx (by norm_num) hp.le,show (1:ℝ)/2*p = p/2 by ring]

theorem value_square (hp : 0 < p) (ht : H.PosSemidef) (K : I → Alg d) (G : Alg d) :
    value p H G K ^ 2 = sn (p/2) (G*Block.act K H*Gᴴ) := by
  apply score_square hp
  apply PosSemidef.mul_mul_conjTranspose_same
  apply nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun _ _ => (ht.mul_mul_conjTranspose_same _).nonneg

def stripMean (B : Block.Circuit d) (P : Finset S) (η H γ : Alg d)
    (s : ℝ) (ν : Measure ℝ) (z : ℂ) :=
  ∫ u, stripValue B P η H γ s u z ∂ν

theorem mean_bound (B : Block.Circuit d) (P : Finset S) (η H γ : Alg d)
    (s : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℂ)
    (hs : ∀ u, ‖stripValue B P η H γ s u z‖ ≤ r) :
    ‖stripMean B P η H γ s ν z‖ ≤ r := by
  apply (norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hs)).trans_eq
  simp

end Barrier.Multi


