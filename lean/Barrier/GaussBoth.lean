import Barrier.GaussCont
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

variable {Y₀ : Type} [TopologicalSpace Y₀] {j : Y₀ → ℝ} {k : Y₀ → ℂ}

theorem strip_cont (hη : η.PosDef) (hb : B₀.full.IsHermitian) (P : Finset S)
    (L ξ : Alg d) (s : ℝ) (hj : Continuous j) (hk : Continuous k) :
    Continuous (fun x => stripValue B₀ P η L ξ s (j x) (k x)) := by
  apply sample_cont hη hb P L s hj hk
  · unfold Circuit.relative Circuit.transform Block.link clock Circuit.point flow
    fun_prop
  · unfold stripFactor stripInverse Circuit.error Block.link clock Circuit.point Block.phase mpow flow
    fun_prop

theorem model_cont (hη : η.PosDef) (h : Interaction d) (β : ℝ)
    (P R : Finset S) (G L : Alg d) (s : ℝ) (hj : Continuous j) (hk : Continuous k) :
    Continuous (fun x => companion h β P R G η L s (j x) (k x)) := by
  apply sample_cont hη (energy_herm h β) P L s hj hk
  · unfold flow
    fun_prop
  · unfold commonLeft commonRight Block.phase flow
    fun_prop

theorem window_int {E : Type} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) (ha : 0 < mass a) : Integrable g (window a) := by
  have := window_prob ha
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-a) a) hg.continuousOn
  exact (integrable_const K).mono' hg.aestronglyMeasurable
    ((window_ae a).mono fun x hx => hK x (abs_le.mp hx))


end Barrier.Multi


