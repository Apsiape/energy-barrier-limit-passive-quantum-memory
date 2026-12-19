import Barrier.GrowthMean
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

theorem cost_norm (h : Cost P R 1 H c) : ‖H‖ ≤ c := by
  have := config_ne d
  obtain ⟨ψ,hψ,he⟩ := exists_dual_vector'' ℂ H
  have ht (X : Alg d) : ‖ψ X‖ ≤ 1*‖X‖ :=
    (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))
  have hv : Valid P R 1 ψ := by
    refine ⟨ht,?_⟩
    intro L M _ _
    exact (ht _).trans (by rw [one_mul]; exact norm_mul_le _ _)
  simpa [he] using h ψ hv

attribute [local fun_prop] ce_diff

theorem compare_slope (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hk : InsideSize h μ.β G b) (hu : |u| ≤ windowSize μ*w)
    (hp : 10 ≤ p) (hb : 30*b ≤ p)
    (ht : 16*p*Real.exp (-(windowSize μ*w))*Real.exp 2 ≤ trial p)
    (hy : 2*bill μ R.card w ≤ trial p) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let K := μ.β • energy h
    ‖deriv (commonRight K G s u) 0 - deriv (joint h μ.β X Z G s u) 0‖ ≤ 1 := by
  intro X Z K
  have hK : K.IsHermitian := energy_herm _ _
  have hn := (norm_nonneg _).trans hk.full
  have h₁ : Growth (commonRight K G s u) p := by
    constructor
    · unfold commonRight
      fun_prop
    intro z hz
    exact (right_size hK hG hk.full hk.perturbed ⟨e.low,e.high,hz⟩ u).mono (by linarith)
  have h₂ : Growth (joint h μ.β X Z G s u) p := by
    constructor
    · unfold joint commonLeft commonRight
      fun_prop
    intro z hz
    exact (joint_size hk hG X Z ⟨e.low,e.high,hz⟩ u).mono (by linarith)
  apply slope_comparison h₁ h₂ hp ((abs_nonneg _).trans hu) ht
  intro t ht'
  have he := cost_norm (first_factor hh hl e hg hG hu ht' zero_le_one).2
  have hz : (phase K s (u+t))ᴴ = flow K (((2*s*(u+t):ℝ):ℂ)*Complex.I) := by
    rw [Block.phase,flow_adj hK]
    simp [map_ofNat]
  rw [hz] at he
  rw [joint,left_near,right_near hK hG,right_near (show (Schatten.inside h μ.β Xᶜ).IsHermitian from energy_herm _ _) hG,shifts_adj hK hG]
  have hm : flow K (((-2*s*u:ℝ):ℂ)*Complex.I) = Block.phase K s u := by
    simp [Block.phase]
  rw [hm]
  exact he.trans hy


end Barrier.Multi


