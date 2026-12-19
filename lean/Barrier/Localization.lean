import Barrier.LocalizeU
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Layout
variable {B : Layout}

def gainF (B : Layout) (μ : Micro) (q : ℝ) :=
  factorCost μ B.N B.w B.M B.e (uniformBounds μ).m₀ B.J q

def lossF (B : Layout) (μ : Micro) :=
  loss B.N B.w B.M (lowB μ B.e (uniformBounds μ).m₀ B.J)

def rate (B : Layout) (μ : Micro) := max 1 (max (B.lossA μ) (B.lossF μ))

def price (B : Layout) (μ : Micro) :=
  2*(B.gainF μ (B.rate μ) + B.gainA μ (B.rate μ))

def duration (B : Layout) (μ : Micro) := B.limitA μ (B.rate μ)

theorem duration_pos (B : Layout) (μ : Micro) : 0 < B.duration μ := B.limitA_pos _ _

theorem rate_ge (B : Layout) (μ : Micro) : 1 ≤ B.rate μ := le_max_left _ _

theorem gainF_nonneg (B : Layout) (μ : Micro) (q : ℝ) : 0 ≤ B.gainF μ q :=
  factorCost_nonneg _ _ _ _ _ _ B.nonneg _

theorem price_nonneg (B : Layout) (μ : Micro) : 0 ≤ B.price μ :=
  mul_nonneg (by norm_num) (add_nonneg (B.gainF_nonneg _ _) (B.gainA_nonneg _ _))

/-- Localization in the two required norms. The rate, coefficient and
positive time range depend only on the microscopic and layout bounds.
The sole global smallness condition concerns the total error budget. -/
theorem localization (hD : μ.D = 2)
    (hr : B.Interfaces periodic loc R g₀ K K' j root lines V T)
    (hk : K.IsHermitian) (hk' : K'.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (hs : 0 ≤ s) (ht : s ≤ B.duration μ) (hj : 0 ≤ j)
    (he : B.price μ * Fintype.card τ * Real.exp (-(B.rate μ)*j) ≤ 1) :
    let Y := ∑ i, V i
    let F := rightFlow (genB K Y) 1
    let F' := rightFlow (genB K' Y) 1
    let U := leftFlow (genA K Y) 1
    let U' := leftFlow (genA K' Y) 1
    ‖F⁻¹ * F' - 1‖ + ‖kick (μ.β • energy g₀) s (U' * Uᴴ) - 1‖ ≤
      B.price μ * Fintype.card τ * Real.exp (-(B.rate μ)*j) := by
  let q := B.rate μ
  let a := Fintype.card τ * B.gainA μ q * Real.exp (-q*j)
  let b := Fintype.card τ * B.gainF μ q * Real.exp (-q*j)
  have ha : 0 ≤ a := by have := B.gainA_nonneg μ q; unfold a; positivity
  have hb : 0 ≤ b := by have := B.gainF_nonneg μ q; unfold b; positivity
  have hp : B.price μ * Fintype.card τ * Real.exp (-q*j) = 2*b + 2*a := by
    unfold price b a q
    ring
  have hsmall := hp.ge.trans he
  have hq : B.lossA μ ≤ q ∧ B.lossF μ ≤ q :=
    max_le_iff.mp (le_max_right _ _)
  have hm := localize_F hD hk hk' hv hr.roots B.nonneg hr.across hj hq.2
    (show b ≤ 1/2 by linarith)
  have hu := localize_U hD hr hk hk' hv hs ht hq.1 hj (show a ≤ 1/2 by linarith)
  exact (add_le_add hm hu).trans_eq hp.symm

end Layout
end Barrier.Thermal

