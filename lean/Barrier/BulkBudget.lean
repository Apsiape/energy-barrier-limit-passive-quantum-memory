import Barrier.RegularTime
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {d : Sites S} {h : Interaction d} {μ : Micro}
  {n : ℕ} {periodic : Bool} {loc : S → Point μ n}

def allowance (μ : Micro) : ℝ :=
  1 + 2 * μ.occupancy * ((μ.dim:ℝ) + μ.z * (uniformBounds μ).J₀)

theorem allowance_pos (μ : Micro) : 0 < allowance μ := by
  have hj := (uniformBounds μ).hJ
  unfold allowance
  positivity

theorem extensive (hl : LocalBounds μ n periodic loc h)
    {ρ σ : Op (Config d × Config d)} (hρ : State ρ) (hσ : State σ) :
    let K := withSystem (Config d) (μ.β • energy h)
    free K ρ - free K σ ≤ allowance μ * (n:ℝ)^μ.D := by
  intro K
  have := hρ.left.inhabited
  apply (active_reduction hl hρ hσ).trans
  have hs : (Fintype.card S:ℝ) ≤ (n:ℝ)^μ.D * μ.occupancy := by
    have h₁ := Grid.Layout.sites_count (physical_all hl)
    rw [Finset.card_univ] at h₁
    exact_mod_cast h₁
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hj := (uniformBounds μ).hJ
  have ht := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (μ.dim:ℝ) + μ.z * (uniformBounds μ).J₀ by positivity)
  unfold allowance
  linarith [Ancilla.config_log hl,show 0 ≤ (n:ℝ)^μ.D by positivity]

end Barrier.Production

