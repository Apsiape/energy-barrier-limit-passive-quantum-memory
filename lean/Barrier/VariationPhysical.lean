import Barrier.VariationLower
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

variable {β : ℝ}


def changeTest (h : Interaction d) (β : ℝ) (P R : Finset S) (H : Alg d) :=
  lossTest P H (leftSlope h β P R - QIT.mlog H)

theorem physical_variation (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hk : InsideSize h μ.β G b) (hu : |u| ≤ windowSize μ*w)
    (hp : 10 ≤ p) (hb : 30*b ≤ p)
    (ht : 16*p*Real.exp (-(windowSize μ*w))*Real.exp 2 ≤ trial p)
    (hy : 2*bill μ R.card w ≤ trial p)
    (hη : State η) (hη' : η.PosDef) (hH : H.PosDef) (hξ : QIT.mlog ξ = μ.β • energy h + G) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let K := μ.β • energy h
    (-(1-2*s))*QIT.relEnt η ξ - 1 +
        (reading (sqr η (phase K s u)) (changeTest h μ.β X Z H)).re ≤
      (deriv (companion h μ.β X Z G η H s u) 0).re := by
  intro X Z K
  have hg' : Supported d Xᶜ G :=
    support_mono hg (compl_le_compl (Block.below_mono R ℓ (by omega)))
  have he := compare_slope hh hl e hg hG hk hu hp hb ht hy
  have hK : K.IsHermitian := energy_herm _ _
  dsimp only at he
  rw [(right_slope hK G s u).deriv,(joint_slope h μ.β X Z G s u).deriv] at he
  rw [companion_slope h μ.β X Z hg' hη' hH s u]
  exact variation_lower hη hη' hH hK hξ he _

theorem integral_lower {ν : Measure ℝ} [IsProbabilityMeasure ν] {φ ψ : ℝ → ℂ}
    (hi : Integrable φ ν) (hj : Integrable ψ ν)
    (hl : ∀ᵐ u ∂ν, a - 1 + (ψ u).re ≤ (φ u).re) (he : ‖∫ u, ψ u ∂ν‖ ≤ 1) :
    a - 2 ≤ (∫ u, φ u ∂ν).re := by
  have h := integral_mono_ae ((integrable_const _).add hj.re) hi.re hl
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hj.re,integral_const,probReal_univ,one_smul,
    integral_re hj,integral_re hi] at h
  change a - 1 + (∫ u, ψ u ∂ν).re ≤ (∫ u, φ u ∂ν).re at h
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1]


end Barrier.Multi


