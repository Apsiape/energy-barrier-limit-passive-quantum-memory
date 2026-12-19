import Barrier.ShellIntegral
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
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



def moment (ν : Measure ℝ) (k : ℝ → ℂ) (v : ℝ) :=
  ∫ t, ‖k t‖ * Real.exp (v*|t|) ∂ν

def filtered (ν : Measure ℝ) (k : ℝ → ℂ) (H X : Alg d) :=
  ∫ t, k t • LightCone.evolve H X t ∂ν

theorem integrable_evolve (hh : H.IsHermitian) (hk : Integrable k ν) (X : Alg d) :
    Integrable (fun t => k t • LightCone.evolve H X t) ν := by
  have he : Continuous (LightCone.evolve H X) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  apply (hk.norm.mul_const ‖X‖).mono' (hk.aestronglyMeasurable.smul he.aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    change ‖k t • LightCone.evolve H X t‖ ≤ _
    rw [norm_smul,evolve_norm hh]

theorem filtered_bound (hh : H.IsHermitian) (hk : Integrable k ν)
    {v C : ℝ} (hm : Integrable (fun t : ℝ => ‖k t‖ * Real.exp (v*|t|)) ν)
    (he : ∀ t, shellCost Z (LightCone.evolve H X t) q m ≤ C * Real.exp (v*|t|)*‖X‖) :
    shellCost Z (filtered ν k H X) q m ≤ C * moment ν k v * ‖X‖ := by
  have ht : Integrable (fun t : ℝ => C * (‖k t‖ * Real.exp (v*|t|)) * ‖X‖) ν :=
    (hm.const_mul C).mul_const _
  apply le_trans _ (show (∫ t, C * (‖k t‖ * Real.exp (v*|t|)) * ‖X‖ ∂ν) ≤
    C * moment ν k v * ‖X‖ by rw [integral_mul_const,integral_const_mul,moment])
  refine integral_shell_bound (integrable_evolve hh hk X) ht fun t => ?_
  rw [shell_smul]
  exact (mul_le_mul_of_nonneg_left (he t) (norm_nonneg _)).trans_eq (by ring)

/-- The filter may use an arbitrary time measure. One exponential moment at
the speed corresponding to q+1 suffices for the expansion of rate q. -/
theorem filtered_localization (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hne : P.Nonempty) (hx : Supported d P X) (hq : 0 ≤ q) (hk : Integrable k ν)
    (hm : Integrable (fun t : ℝ => ‖k t‖ *
      Real.exp (speed (uniformBounds μ) (q+1) μ.r * |t|)) ν) :
    let Z := balls periodic loc R P
    let Y := filtered ν k (μ.β • energy h) X
    let b := uniformBounds μ
    (∀ n, Supported d (Z n) (shell Z Y n)) ∧
      (∑ n ∈ Finset.range (L+1), shell Z Y n = Y) ∧
      shellCost Z Y q L ≤ frontCost b P q * moment ν k (speed b (q+1) μ.r) * ‖X‖ := by
  intro Z Y b
  have hh := energy_herm h μ.β
  refine ⟨shell_supported (balls_mono _ _ _ _) Y,shell_exact ?_,
    filtered_bound hh hk hm (fun t => (real_localization hl hp hne hx t).2.2 q hq)⟩
  unfold Z
  rw [balls_last periodic loc R hne]
  refine integral_support (integrable_evolve hh hk X) fun t => ?_
  exact support_iff_miss.mpr fun x hx' i j =>
    (support_iff_miss.mp (physical_support hl hp hx t) x hx' i j).smul_left _

end Barrier.LightCone

