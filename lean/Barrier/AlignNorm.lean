import Barrier.RegularTest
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

theorem align_norm (hx : ‖X‖ ≤ b) (hu : ‖U-1‖ ≤ a) (ha : a ≤ 1/2)
    (ht : ‖X*U-U*Y‖ ≤ a*(1+10*b)) :
    ‖X-Y‖ ≤ 4*a*(1+10*b) := by
  have hp := (norm_nonneg _).trans hu
  have hb := (norm_nonneg _).trans hx
  have hv : ‖Y‖ ≤ ‖X-Y‖ + b := by
    have he := norm_le_norm_sub_add Y X
    rw [norm_sub_rev] at he
    exact he.trans (add_le_add_right hx _)
  have h₁ := (norm_mul_le X (U-1)).trans (mul_le_mul hx hu (norm_nonneg _) hb)
  have h₂ := (norm_mul_le (U-1) Y).trans (mul_le_mul hu hv (norm_nonneg _) hp)
  have he : X-Y = (X*U-U*Y) - X*(U-1) + (U-1)*Y := by noncomm_ring
  have hl := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ht h₁)) h₂)
  rw [← he] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right ha (norm_nonneg (X-Y)),hp,mul_nonneg hp hb]

theorem align_log (hq : Q ⊆ P) (hh : H.IsHermitian) (hl : L.IsHermitian)
    (hl' : Supported d Qᶜ L) (hc : Supported d P (H-L))
    (hm : ‖QIT.mlog M‖ ≤ b) (hn : ‖H‖ ≤ b) (hr : ‖L‖ ≤ b)
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      ‖cocycle (-QIT.mlog M) H t-averageOut P (cocycle (-QIT.mlog M) H t)‖ ≤ a)
    (ha : a ≤ 1/2) :
    ∃ Z : Alg d, Supported d Qᶜ Z ∧ Z.IsHermitian ∧
      ‖QIT.mlog M - (-H + Z)‖ ≤ 4*a*(1+10*b) := by
  have hm' : ‖-QIT.mlog M‖ ≤ b := by rwa [norm_neg]
  obtain ⟨Z,W,hz,hZ,hw,hw'⟩ := exterior_alignment hq (log_herm M).neg hh
    (show (0:Alg d).IsHermitian by simp) hl (zero_support _ _) hl' hc (by
      rw [sub_zero]; exact hm') hn hr he
  rw [add_zero] at hw'
  refine ⟨-Z,?_,hZ.neg,?_⟩
  · simpa using support_scalar hz (-1)
  rw [← neg_add,sub_neg_eq_add,← norm_neg,neg_add,← sub_eq_add_neg]
  exact align_norm hm' hw ha hw'

end Barrier.Nested


