import Barrier.StripWindow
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

attribute [local fun_prop] ce_diff

theorem sample_entire (P : Finset S) (η W H : Alg d) (s : ℝ)
    {q k : ℂ → Alg d} (hq : Differentiable ℂ q) (hk : Differentiable ℂ k) :
    Differentiable ℂ (fun z => sample P η W H (q z) (k z) s z) := by
  simp only [sample,petz_adj]
  change Differentiable ℂ (fun z => trCLM (Config d) (mpow (localState η W P) (-z) *
    averageMap d P (Wᴴ*mpow η (1+2*(s:ℂ)*z)*q z) *
    (mpow (averageOut P H) (z-1)*mpow H (1-z))*k z))
  refine (trCLM _).differentiable.comp (((Differentiable.mul ?_ ((averageMap d P).differentiable.comp
    ((differentiable_const Wᴴ |>.mul ?_).mul hq))).mul ?_).mul hk)
  all_goals unfold mpow; fun_prop

theorem strip_diff (B : Circuit d) (P : Finset S) (η H ξ : Alg d) (s u : ℝ) :
    Differentiable ℂ (stripValue B P η H ξ s u) := by
  unfold stripValue
  apply sample_entire
  · unfold Circuit.relative Circuit.transform Block.link clock
    fun_prop
  · unfold stripFactor stripInverse Circuit.error Block.link clock mpow
    fun_prop

theorem companion_diff (h : Interaction d) (β : ℝ) (P R : Finset S) (G η H : Alg d) (s u : ℝ) :
    Differentiable ℂ (companion h β P R G η H s u) := by
  unfold companion
  apply sample_entire
  · fun_prop
  · unfold commonLeft commonRight
    fun_prop

theorem strip_entire (hη : η.PosDef) (hb : B₀.full.IsHermitian) (P : Finset S)
    (H ξ : Alg d) (s : ℝ) (ha : 0 < mass a) :
    Differentiable ℂ (stripMean B₀ P η H ξ s (window a)) := by
  intro z
  apply (window_deriv (F := stripValue B₀ P η H ξ s) ha _ (strip_diff _ _ _ _ _ _) z).2.differentiableAt
  exact strip_cont hη hb P H ξ s continuous_fst continuous_snd

theorem model_deriv (hη : η.PosDef) (h : Interaction d) (β : ℝ) (P R : Finset S)
    (G H : Alg d) (s : ℝ) (ha : 0 < mass a) (z : ℂ) :
    let D := fun u => deriv (companion h β P R G η H s u) z
    Integrable D (window a) ∧
      HasDerivAt (modelMean h β P R G η H s (window a)) (∫ u, D u ∂window a) z := by
  apply window_deriv (F := companion h β P R G η H s) ha _ (companion_diff _ _ _ _ _ _ _ _) z
  exact model_cont hη h β P R G H s continuous_fst continuous_snd

theorem model_entire (hη : η.PosDef) (h : Interaction d) (β : ℝ) (P R : Finset S)
    (G H : Alg d) (s : ℝ) (ha : 0 < mass a) :
    Differentiable ℂ (modelMean h β P R G η H s (window a)) :=
  fun z => (model_deriv hη h β P R G H s ha z).2.differentiableAt


end Barrier.Multi


