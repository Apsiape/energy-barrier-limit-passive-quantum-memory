import Barrier.NearModel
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

def nearError (μ : Micro) (n w : ℕ) (v : ℝ) :=
  Real.sqrt (Real.exp (-((2*decay μ-v)*w)))*(1+2*bill μ n w) +
    Real.sqrt (Real.exp (v*w))*(2*bill μ n w)

theorem near_uniform (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hη : State η) (hp : η.PosDef) (hlog : ‖QIT.mlog η‖ ≤ b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hm : ‖μ.β • energy h‖ ≤ m)
    (hc : Real.exp (-v*w)*premium μ R.card w s m ≤ 1/2)
    (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hξ : QIT.mlog ξ = μ.β • energy h + G) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let B := circuit hh hl e.wide
    ∃ T, Cover (mean η B.full s ν) T (Real.exp (-v*w)*premium μ R.card w s m) ∧
      (∀ P, (averageOut P T).PosDef ∧ ‖QIT.mlog (averageOut P T)‖ ≤ b+Real.log 2) ∧
      ∀ u t : ℝ, |u| ≤ windowSize μ*w → |t| ≤ windowSize μ*w →
        ‖stripValue B X η (averageOut Z T) ξ s u (t*Complex.I) -
          companion h μ.β X Z G η (averageOut Z T) s u (t*Complex.I)‖ ≤
          nearError μ R.card w v := by
  intro X Z B
  obtain ⟨T,hT,hp',he⟩ := uniform hh hl e hη hp hlog ν hm hc
  refine ⟨T,hT,hp',?_⟩
  intro u t hu ht
  have hz : Supported d (below R ℓ (30*w)) (averageOut Z T) := by
    simpa only [Z,compl_compl] using avg_support Z T
  have hn : |u+t| ≤ width μ w := (abs_add_le _ _).trans
    ((add_le_add hu ht).trans_eq (two_mul _).symm)
  obtain ⟨hf,hb⟩ := he (u+t) (abs_le.mp hn) (X ∪ Z)
  simp only [← avg_union] at hf hb
  rw [companion_near _ _ _ _ hG]
  apply near_physical hh hl e hg hG hu ht hη hp (avg_state Z hT.density)
    (hp' Z).1 hz hξ (Real.exp_pos _) (Real.exp_pos _)
  · exact hb
  · exact hf

end Barrier.Multi


