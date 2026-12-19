import Barrier.SmoothLoss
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


def weighted (η H : Alg d) (s : ℝ) :=
  flow H (-(s:ℂ)) * positivePower η (1+2*s) * (flow H (-(s:ℂ)))ᴴ

def score (K : I → Alg d) (η H : Alg d) (s : ℝ) :=
  value (exponent s) (weighted η H s) (flow H s) K

theorem weighted_eq (hp : η.PosDef) (H : Alg d) (s : ℝ) :
    weighted η H s = testInput η (flow H (-(s:ℂ))) s := by
  have := config_ne d
  rw [weighted,pp_flow hp,testInput,mpow]
  push_cast
  rfl

theorem exponent_range (hs : 0 ≤ s) (ht : s < 1/2) : 1 < exponent s ∧ exponent s ≤ 2 := by
  refine ⟨(Real.holderConjugate_iff.mp (dual_pair hs ht)).1,?_⟩
  rw [exponent,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

theorem smooth_moment (hk : Discards P Q K) (hη : State η)
    (hh : H.IsHermitian) (hb : ‖H‖ ≤ b)
    (hd : (Fintype.card (Config d) : ℝ) ≤ Real.exp b) (hs : 0 ≤ s) (ht : s < 1/2) :
    score K (dust η (dose b)) H s ^ exponent s ≤
      score K η H s ^ exponent s + Real.exp (-23*b) ^ (exponent s/2) * Fintype.card (Config d) := by
  have hn := (norm_nonneg _).trans hb
  have h₁ : |(s:ℂ).re| ≤ 2 := by rw [Complex.ofReal_re,abs_of_nonneg hs]; linarith
  have h₂ : |(-(s:ℂ)).re| ≤ 2 := by rwa [Complex.neg_re,abs_neg]
  have hp : 1 ≤ 1+2*s := by linarith
  have he := dust_power hη hp (Real.exp_pos _).le (dose_le hn)
  have hm := output_order hk (cap_flow hh hb h₂) (cap_flow hh hb h₁) hd he
  have hρ := dust_state hη (Real.exp_pos _).le (dose_le hn)
  obtain ⟨h₃,h₄⟩ := exponent_range hs ht
  exact moment_le (transport_pos K _ _ (pp_nonneg hρ.1 (zero_le_one.trans hp)))
    (transport_pos K _ _ (pp_nonneg hη.1 (zero_le_one.trans hp)))
    (zero_lt_one.trans h₃) h₄ (Real.exp_pos _).le hm


end Barrier.Multi


