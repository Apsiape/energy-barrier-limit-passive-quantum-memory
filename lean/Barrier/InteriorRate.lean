import Barrier.InteriorLog
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

def margin (μ : Micro) (R : Finset S) (t : ℝ) :=
  t + 8 * regionSize (uniformBounds μ) R + 1

def drift (μ : Micro) (F R : Finset S) (t : ℝ) (k : ℕ) :=
  k * (4 * avgCost μ F R t 1 * (1 + 10 * margin μ R t))

structure Scale (μ : Micro) (F R : Finset S) (t : ℝ) (k : ℕ) : Prop where
  deep : μ.r ≤ t
  moment : 1 < k
  localTime : 1/(2*(k:ℝ)) ≤ s₀ (uniformBounds μ)
  short : (2*t+1) * (1/(2*(k:ℝ))) * adCost (uniformBounds μ) * 4 ≤ 1/2
  volume : 4*ballScale μ t * (1/(2*(k:ℝ))) ≤ 1
  near : avgCost μ F R t 1 ≤ 1/2
  charge : k * Real.exp (-t) + 2*drift μ F R t k ≤ 1

theorem Scale.time (hs : Scale μ F R t k) : |-(1/(2*(k:ℝ)))| ≤ 1 := by
  have hk : 1 < (k:ℝ) := by exact_mod_cast hs.moment
  rw [abs_neg,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem Scale.error (hs : Scale μ F R t k) : 2*drift μ F R t k ≤ 1 :=
  (le_add_of_nonneg_left (by positivity)).trans hs.charge

theorem log_scale (hk : 1 < k) (hm : M.PosDef) (hh : H.IsHermitian)
    (hz : Supported d Qᶜ L) (hl : L.IsHermitian)
    (he : ‖QIT.mlog M - (-((2 * -(1/(2*(k:ℝ)))) • H) + L)‖ ≤ a) :
    ∃ T : Alg d, T.IsHermitian ∧ Supported d Qᶜ (T-H) ∧
      ‖QIT.mlog (M^k) - T‖ ≤ k * a := by
  have hp : 0 < (k:ℝ) := by positivity
  refine ⟨H + (k:ℝ) • L,hh.add (hl.smul (by simp [IsSelfAdjoint])),?_,?_⟩
  · rw [add_sub_cancel_left]
    exact support_scalar hz _
  have hu := mul_le_mul_of_nonneg_left he hp.le
  rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,smul_add,smul_neg,smul_smul,Real.norm_of_nonneg hp.le,
    show (k:ℝ)*(2 * -(1/(2*(k:ℝ)))) = -1 by field_simp,neg_one_smul,neg_neg,
    ← log_nat hm] at hu
  exact hu

end Barrier.Nested


