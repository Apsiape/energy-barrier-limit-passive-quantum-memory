import Barrier.SmoothScore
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

variable {δ : ℝ}


theorem remove_dust (hk : Discards P Q K) (hη : State η)
    (hh : H.IsHermitian) (hb : ‖H‖ ≤ b)
    (hd : (Fintype.card (Config d) : ℝ) ≤ Real.exp b) (hs : 0 ≤ s) (ht : s < 1/2)
    (hf : ‖QIT.mlog ξ‖ ≤ b) (hb' : 10 ≤ b)
    (hu : Real.exp (-(1-2*s)*QIT.relEnt (dust η (dose b)) ξ/2 - 6) <
      score K (dust η (dose b)) H s) :
    Real.exp (-(1-2*s)*QIT.relEnt η ξ/2 - 8) < score K η H s := by
  obtain ⟨hp,hp'⟩ := exponent_range hs ht
  have hd' := smooth_moment hk hη hh hb hd hs ht
  have hn := (norm_nonneg _).trans hb
  have hq : (1-2*s)*QIT.relEnt η ξ ≤ b :=
    (mul_le_mul_of_nonneg_left (relative_le hη hf) (by linarith : 0 ≤ 1-2*s)).trans
      (mul_le_of_le_one_left hn (by linarith))
  apply absorb hb' hp.le hp' hd (by linarith) hd' (Schatten.nonneg _ _)
  apply lt_of_le_of_lt _ hu
  rw [Real.exp_le_exp]
  have hl := dust_charge (δ := dose b) hη hf hd (Real.exp_pos _).le (dose_le hn)
  have hl' : QIT.relEnt (dust η (dose b)) ξ ≤ QIT.relEnt η ξ + 1 := by
    linarith [dose_charge hn]
  linarith [mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ 1-2*s)]


end Barrier.Multi


