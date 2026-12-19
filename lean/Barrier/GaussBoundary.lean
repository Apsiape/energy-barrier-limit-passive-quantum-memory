import Barrier.GaussBoth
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

theorem near_boundary (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hη : State η) (hp : η.PosDef) (hlog : ‖QIT.mlog η‖ ≤ b)
    (hm : ‖μ.β • energy h‖ ≤ m) (ha : 0 < mass (windowSize μ*w))
    (hc : Real.exp (-v*w)*premium μ R.card w s m ≤ 1/2)
    (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hξ : QIT.mlog ξ = μ.β • energy h + G) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let B := circuit hh hl e.wide
    let a := windowSize μ*w
    let c := Real.exp (-v*w)*premium μ R.card w s m
    ∃ T, Cover (mean η B.full s law) T c ∧
      (∀ P, (averageOut P T).PosDef ∧ ‖QIT.mlog (averageOut P T)‖ ≤ b+Real.log 2) ∧
      ∀ t : ℝ, |t| ≤ a →
        let f := stripMean B X η (averageOut Z T) ξ s (window a)
        let g := modelMean h μ.β X Z G η (averageOut Z T) s (window a)
        ‖f (t*Complex.I) - g (t*Complex.I)‖ ≤ nearError μ R.card w v ∧
        ‖g (t*Complex.I)‖ ≤ (mass a)⁻¹ * (Real.exp (t^2) * (1+c)) := by
  intro X Z B a c
  obtain ⟨T,hT,ht,he⟩ := near_uniform hh hl e hη hp hlog law hm hc hg hG hξ
  have hc' : 0 ≤ c := by
    have h₀ : 0 ≤ 2*c := (le_trans (le_of_le_of_eq (Schatten.nonneg 1 _) (sn_one _)) hT.close)
    linarith
  refine ⟨T,hT,ht,?_⟩
  intro t h₁ f g
  have hx : Supported d Xᶜ G :=
    support_mono hg (compl_le_compl (Block.below_mono R ℓ (by omega)))
  refine ⟨?_,model_bound h μ.β X Z hη hp hx hG hc' hT (ht Z).1 a t⟩
  apply window_diff ha _ _ (fun u hu => he u t hu h₁)
  · exact window_int (strip_cont (B₀ := B) hp (energy_herm h μ.β) X _ _ s
      continuous_id continuous_const) ha
  · exact window_int (model_cont hp h μ.β X Z _ _ s continuous_id continuous_const) ha


end Barrier.Multi


