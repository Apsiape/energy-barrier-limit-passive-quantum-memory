import Barrier.MultiMean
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

open Thermal.Visible
variable {P : Finset S}

theorem avg_trace (P : Finset S) (η : Alg d) : trace (averageOut P η) = trace η := by
  simpa [avg_one] using avg_dual P η 1

theorem avg_state (P : Finset S) (h : State η) : State (averageOut P η) := by
  have ht := avg_mono P h.1.nonneg
  have hz : averageOut P (0:Alg d) = 0 := (averageMap d P).map_zero
  rw [hz] at ht
  exact ⟨ht.posSemidef,(avg_trace _ _).trans h.2⟩

theorem avg_floor (P : Finset S) (h : r • (1:Alg d) ≤ η) :
    r • (1:Alg d) ≤ averageOut P η := by
  simpa [avg_smul,avg_one] using avg_mono P h

theorem avg_bound (P : Finset S) (h : η ≤ r • ξ) :
    averageOut P η ≤ r • averageOut P ξ := by
  simpa [avg_smul] using avg_mono P h

theorem Cover.floor (h : Cover η ξ c) (hη : r • (1:Alg d) ≤ η) :
    (r/2) • (1:Alg d) ≤ ξ := by
  have he := (smul_le_smul_of_nonneg_left hη (by norm_num : (0:ℝ) ≤ 1/2)).trans h.lower
  rwa [smul_smul,show 1/2*r = r/2 by ring] at he

end Barrier.Multi


