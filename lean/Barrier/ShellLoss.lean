import Barrier.VisibleApprox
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

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

variable {Φ : Alg d →L[ℂ] Alg d}

theorem shell_loss (hz : Monotone Z) (he : ∑ n ∈ Finset.range (m+1), shell Z X n = X)
    (hc : 0 ≤ C) (h₀ : ∀ n : ℕ, (n:ℝ) < j → ∀ Y, Supported d (Z n) Y → Φ Y = Y)
    (h₁ : ∀ n : ℕ, ∀ Y, Supported d (Z n) Y → ‖Φ Y‖ ≤ C*Real.exp (q*n)*‖Y‖)
    (hq : 0 ≤ q) :
    ‖Φ X - X‖ ≤ (C+1)*Real.exp (-j)*shellCost Z X (q+1) m := by
  conv_lhs => rw [← he,map_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [shellCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hs := shell_supported hz X n
  by_cases hn : (n:ℝ) < j
  · rw [h₀ n hn _ hs,sub_self,norm_zero]
    positivity
  have he' : 1 ≤ Real.exp (q*n) := Real.one_le_exp (by positivity)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (h₁ n _ hs) (le_mul_of_one_le_left (norm_nonneg _) he')).trans
  rw [← mul_assoc,← add_mul,← add_one_mul,mul_assoc (C+1) (Real.exp (-j)),← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith [not_lt.mp hn]

theorem perRoot_step (B : Layout) (μ : Micro) (e n : ℕ) :
    perRoot B μ (e+n) = perRoot B μ e * Real.exp (B.lossF μ*n) := by
  unfold perRoot amp Layout.lossF loss
  rw [Nat.cast_add,mul_assoc (2*_ : ℝ),← Real.exp_add]
  congr 2
  ring

theorem perRoot_nonneg (B : Layout) (μ : Micro) (e : ℕ) : 0 ≤ perRoot B μ e :=
  amp_nonneg _ _ _ _ _ _

theorem lossF_nonneg (B : Layout) (μ : Micro) : 0 ≤ B.lossF μ :=
  mul_nonneg (by norm_num : (0:ℝ) ≤ 24)
    (loadBound_nonneg _ _ _ (rootCost_nonneg _ _ _ B.nonneg _ _))

def fluctuation (B : Layout) (μ : Micro) (j t : ℝ) :=
  (perRoot B μ B.e+1+1) * Real.exp (-j) *
    (frontCost (uniformBounds μ) (Finset.univ : Finset (Fin (uniformBounds μ).m₀)) (B.lossF μ+1)
      * Real.exp (speed (uniformBounds μ) (B.lossF μ+1+1) μ.r*|t|))

theorem fluctuation_nonneg (B : Layout) (μ : Micro) (j t : ℝ) :
    0 ≤ fluctuation B μ j t := by
  have := perRoot_nonneg B μ B.e
  unfold fluctuation frontCost
  positivity

theorem local_cost_change (hl : Physical μ L periodic loc h Z₀)
    (hp : P ⊆ Z₀) (hn : P.Nonempty) (hc : P.card ≤ (uniformBounds μ).m₀)
    (hx : Supported d P X) (hu : |u| ≤ |t|)
    (h₀ : ∀ n : ℕ, (n:ℝ) < j → ∀ Y, Supported d (balls periodic loc Z₀ P n) Y → Φ Y = Y)
    (h₁ : ∀ n : ℕ, ∀ Y, Supported d (balls periodic loc Z₀ P n) Y →
      ‖Φ Y‖ ≤ (perRoot B μ B.e+1)*Real.exp (B.lossF μ*n)*‖Y‖) :
    let W := LightCone.evolve (μ.β • energy h) X u
    ‖Φ W - W‖ ≤ fluctuation B μ j t * ‖X‖ := by
  obtain ⟨_,he,hv⟩ := real_localization hl hp hn hx u
  have hq := lossF_nonneg B μ
  have hnn := perRoot_nonneg B μ B.e
  apply (shell_loss (balls_mono _ _ _ _) he (by positivity) h₀ h₁ hq).trans
  unfold fluctuation
  rw [mul_assoc _ (_ * Real.exp _) ‖X‖]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (hv _ (by positivity)).trans
  have hs := speed_nonneg (uniformBounds μ) (B.lossF μ+1+1) μ.r
  simp only [frontCost,Finset.card_univ,Fintype.card_fin]
  gcongr

end Visible
end Barrier.Thermal

