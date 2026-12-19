import Barrier.GrowthCommon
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

theorem strip_growth (hh : Sized B₀ b) (hη : State η) (hp : η.PosDef)
    (he : ‖QIT.mlog η‖ ≤ b) (hg : ‖QIT.mlog ξ‖ ≤ b)
    (hH : ‖QIT.mlog H‖ ≤ b) (hP : ‖QIT.mlog (averageOut P H)‖ ≤ b)
    (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (ha : 0 < mass a) (hb : 30*b ≤ p) :
    Growth (stripMean B₀ P η H ξ s (window a)) p := by
  have := window_prob ha
  refine ⟨strip_entire hp hh.full.1 P H ξ s ha,?_⟩
  intro z hz
  apply mean_bound
  intro u
  have ht : RangeOK s z := ⟨hs,hs',hz⟩
  obtain ⟨hq,hf⟩ := hh.controls hg ht u
  exact (cap_sample P hη hp he (phase_unit hh.full.1 s u) hH hP hq hf ht).trans
    (Real.exp_le_exp.mpr hb)

theorem model_growth {β : ℝ} (hk : InsideSize h β G b) (hη : State η) (hp : η.PosDef)
    (he : ‖QIT.mlog η‖ ≤ b) (hg : G.IsHermitian)
    (hH : ‖QIT.mlog H‖ ≤ b) (hP : ‖QIT.mlog (averageOut P H)‖ ≤ b)
    (R : Finset S) (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (ha : 0 < mass a) (hb : 30*b ≤ p) :
    Growth (modelMean h β P R G η H s (window a)) p := by
  have := window_prob ha
  refine ⟨model_entire hp _ _ P R _ _ s ha,?_⟩
  intro z hz
  have ht : RangeOK s z := ⟨hs,hs',hz⟩
  have hn := (norm_nonneg _).trans he
  have hu (u : ℝ) : ‖companion h β P R G η H s u z‖ ≤ Real.exp p := by
    have hq := cap_flow (energy_herm _ _) hk.full (ht.complex_time u).2
    have hf := joint_size hk hg P R ht u
    exact (cap_sample P hη hp he (phase_unit (energy_herm _ _) s u) hH hP
      (hq.mono (by linarith)) (hf.mono (by linarith)) ht).trans (Real.exp_le_exp.mpr hb)
  apply (norm_integral_le_of_norm_le_const (μ := window a) (Eventually.of_forall hu)).trans_eq
  simp


end Barrier.Multi


