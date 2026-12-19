import Barrier.GrowthSample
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

structure Sized (B : Circuit d) (b : ℝ) : Prop where
  full : B.full.IsHermitian ∧ ‖B.full‖ ≤ b
  cut : B.cut.IsHermitian ∧ ‖B.cut‖ ≤ b
  band : B.band.IsHermitian ∧ ‖B.band‖ ≤ b
  thin : B.thin.IsHermitian ∧ ‖B.thin‖ ≤ b

theorem RangeOK.clock_bound (hz : RangeOK s z) (u : ℝ) :
    |(clock s u z).re| ≤ 2 ∧ |(-(clock s u z - s)).re| ≤ 2 := by
  have he : (clock s u z).re = s - 2*s*z.re := by
    simp [clock,Circuit.point,Complex.mul_re,Complex.mul_im]
  rw [Complex.neg_re,abs_neg,Complex.sub_re,Complex.ofReal_re,he]
  constructor
  · exact (abs_sub _ _).trans (by rw [abs_of_nonneg hz.pos]; linarith [hz.half,hz.scaled])
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    linarith [hz.scaled]

theorem cap_link (h : H.IsHermitian ∧ ‖H‖ ≤ b) (g : G.IsHermitian ∧ ‖G‖ ≤ b)
    (hz : |z.re| ≤ 2) : Cap (Block.link H G z) (2*b+2*b) :=
  (cap_flow h.1 h.2 (by rwa [Complex.neg_re,abs_neg] : |(-z).re| ≤ 2)).mul
    (cap_flow g.1 g.2 hz)

theorem Sized.controls (h : Sized B₀ b) (hg : ‖QIT.mlog ξ‖ ≤ b) (hz : RangeOK s z)
    (u : ℝ) : Cap (B₀.relative s (clock s u z)) (8*b) ∧
      Cap (stripFactor B₀ ξ s u z) (12*b) := by
  obtain ⟨hc,hd⟩ := hz.clock_bound u
  have hs : |(-(s:ℂ)).re| ≤ 2 := by
    rw [Complex.neg_re,Complex.ofReal_re,abs_neg,abs_of_nonneg hz.pos]
    linarith [hz.half]
  constructor
  · exact ((cap_flow h.full.1 h.full.2 hs).mul ((cap_flow h.cut.1 h.cut.2 hc).mul
      (cap_link h.thin h.band hc))).mono (by linarith)
  · have he := (cap_link h.band h.thin hc).mul (cap_link h.cut h.full hc)
    have hi := he.mul (cap_flow h.full.1 h.full.2 hd)
    exact ((hi.mul (cap_power hg hz.shift)).mul
      (cap_unit (phase_unit h.full.1 s u))).mono (by linarith)


end Barrier.Multi


