import Barrier.DriveTravel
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
variable (B : Layout)

def pairTime (B : Layout) (μ : Micro) (q : ℝ) :=
  min (B.echoTime μ (2*q+3)) (B.echoTime μ (B.earlier (2*q+3)))

def doublePrice (B : Layout) (μ : Micro) (q : ℝ) :=
  let p := B.earlier (2*q+3)
  pairCost B.N B.w B.M (B.transport (2*q+3)) (B.transport p)
    (B.driver p) (inputDiff μ B.e p * B.J) (inputPrice μ B.e (B.earlier p) * B.J)

theorem pairTime_pos (μ : Micro) (q : ℝ) : 0 < B.pairTime μ q :=
  lt_min (B.echoTime_pos _ _) (B.echoTime_pos _ _)

theorem doublePrice_nonneg (μ : Micro) (q : ℝ) : 0 ≤ B.doublePrice μ q := by
  unfold doublePrice pairCost
  positivity

theorem double_A (hD : μ.D = 2) (hk : Physical μ L periodic loc g₀ R)
    (hh : Physical μ L periodic loc h R) (hh' : Physical μ L periodic loc h' R)
    (hl : B.Boundary periodic loc R (fun _ => True) (μ.β • energy g₀ - μ.β • energy h))
    (hl' : B.Boundary periodic loc R (fun _ => True) (μ.β • energy g₀ - μ.β • energy h'))
    (hf : B.Boundary periodic loc R (fun a => Separated periodic a z j)
      (μ.β • energy h - μ.β • energy h'))
    (he : agree h' h μ.β (region periodic loc P j ∩ R)) (hj : 0 ≤ j)
    (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.pairTime μ q)
    (hv : ‖X‖ ≤ B.J) (hp : P ⊆ R) (hne : P.Nonempty)
    (hb : P ⊆ Planar.radius periodic loc z B.e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X) :
    radial periodic loc z q (kick (μ.β • energy g₀) s (adCalc (μ.β • energy h') cutA X) -
      kick (μ.β • energy g₀) s (adCalc (μ.β • energy h) cutA X)) ≤
      B.doublePrice μ q * Real.exp (-q*j) := by
  let p := B.earlier (2*q+3)
  have hq' : 0 ≤ 2*q+3 := by positivity
  have hp' : 0 ≤ p := hq'.trans (B.earlier_ge hq')
  have hu₁ : s ≤ B.echoTime μ (2*q+3) := (le_min_iff.mp hu).1
  have hu₂ : s ≤ B.echoTime μ p := (le_min_iff.mp hu).2
  have ht : s ≤ smallTime μ p := (le_min_iff.mp hu₁).2
  have ht' : s ≤ smallTime μ (B.earlier p) := (le_min_iff.mp hu₂).2
  have h₀ := B.driver_travel hD hk hl hq' hs hu₁
  have h₁ := B.driver_travel hD hk hl' hq' hs hu₁
  have h₂ := B.driver_travel hD hk hl' hp' hs hu₂
  have H {g : Interaction d} (hg : Physical μ L periodic loc g R) :=
    (input_bound hg hp hne hb hc hx hs ht' (hp'.trans (B.earlier_ge hp'))).trans
      (mul_le_mul_of_nonneg_left hv (inputPrice_nonneg _ _ _))
  rw [echo_scaled _ (energy_herm _ _),echo_scaled _ (energy_herm _ _)]
  refine ((echo_path _ _).scaled s).pair_bound (F := inputDiff μ B.e p * B.J)
    hD ((echo_path _ _).scaled s) h₀ h₁ h₂ (B.transport_nonneg _) (B.transport_nonneg _)
    (B.driver_nonneg p) hq (B.earlier_ge hp') ⟨zero_le_one,le_rfl⟩
    (fun _ hu' => B.driver_far hk hf hp' hs ht hu') (H hh) (H hh') ?_
  apply (input_difference hh' hh he hp hne hb hc hx hs ht hp' hj).trans
  rw [mul_right_comm]
  have hp₂ : 2*q ≤ p := (show 2*q ≤ 2*q+3 by linarith).trans (B.earlier_ge hq')
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (inputDiff_nonneg _ _ _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp₂) hj))
    (Real.exp_pos _).le (mul_nonneg (inputDiff_nonneg _ _ _) B.nonneg)

end Layout
end Barrier.Thermal

