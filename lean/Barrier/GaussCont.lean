import Barrier.GaussModel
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

variable {Y₀ : Type} [TopologicalSpace Y₀]

@[fun_prop] theorem exp_cont : Continuous (NormedSpace.exp : Op A → Op A) :=
  continuous_iff_continuousAt.mpr fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

theorem log_cont {g : Y₀ → Op A} (hg : Continuous g) (hp : ∀ x, (g x).PosDef) :
    Continuous (fun x => QIT.mlog (g x)) :=
  CFC.continuousOn_log.comp_continuous hg (fun x =>
    ⟨(hp x).isHermitian, (hp x).isUnit⟩)

theorem sample_cont (hη : η.PosDef) (hH : H.IsHermitian) (P : Finset S) (L : Alg d) (s : ℝ)
    {u : Y₀ → ℝ} {z : Y₀ → ℂ} {q k : Y₀ → Alg d}
    (hu : Continuous u) (hz : Continuous z) (hq : Continuous q) (hk : Continuous k) :
    Continuous (fun x => sample P η (phase H s (u x)) L (q x) (k x) s (z x)) := by
  have hw := (phase_cont H s).comp hu
  have hτ : Continuous (fun x => QIT.mlog (localState η (phase H s (u x)) P)) :=
    log_cont ((averageMap d P).continuous.comp (sqr_cont η (phase_cont H s) |>.comp hu))
      fun x => local_pd hη (phase_unit hH s _) P
  simp only [sample,petz_adj]
  apply (trCLM _).continuous.comp
  refine ((Continuous.mul ?_ ((averageMap d P).continuous.comp
    ((hw.star.mul ?_).mul hq))).mul ?_).mul hk
  · exact exp_cont.comp (hz.neg.smul hτ)
  · unfold mpow flow
    fun_prop
  · unfold mpow flow
    fun_prop


end Barrier.Multi


