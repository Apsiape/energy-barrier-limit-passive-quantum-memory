import Barrier.GrowthSlope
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

def Trimmed (h : Interaction d) := ∀ i, ¬(h.supp i).Nonempty → h.term i = 0

theorem trim (h : Interaction d) (R : Finset S) : Trimmed (active h R) := by
  intro i hi
  change ¬ (h.supp i).Nonempty at hi
  simp [active,hi]

def sizeBound (μ : Micro) (n : ℕ) := (n:ℝ)*μ.z*(uniformBounds μ).J₀

theorem list_size (hh : Physical μ n periodic loc h R) (ht : Trimmed h)
    (I : Finset (Fin h.count)) :
    ‖total h μ.β I‖ ≤ sizeBound μ R.card := by
  have he : total h μ.β I = total h μ.β (I.filter fun i => (h.supp i).Nonempty) := by
    rw [total,total,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      rw [ht i hi,smul_zero]
  rw [he]
  exact total_norm hh fun i hi => (Finset.mem_filter.mp hi).2

theorem inside_size (hh : Physical μ n periodic loc h R) (ht : Trimmed h) (P : Finset S) :
    ‖Schatten.inside h μ.β P‖ ≤ sizeBound μ R.card := by
  have hb := list_size hh ht (Finset.univ.filter fun i => h.supp i ⊆ P)
  rw [total,Finset.sum_filter] at hb
  rwa [inside_eq]

theorem circuit_size (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (ht : Trimmed h) (hb : sizeBound μ R.card ≤ b) :
    Sized (circuit hh hl hw) b := by
  have hf := (inside_size hh ht R).trans hb
  rw [full_inside hh] at hf
  exact ⟨⟨energy_herm _ _,hf⟩,
    ⟨total_herm _ _ _,(list_size hh ht _).trans hb⟩,
    ⟨total_herm _ _ _,(list_size hh ht _).trans hb⟩,
    ⟨total_herm _ _ _,(list_size hh ht _).trans hb⟩⟩

theorem interaction_size (hh : Physical μ n periodic loc h R) (ht : Trimmed h)
    (he : ‖μ.β • energy h + G‖ + 2*sizeBound μ R.card ≤ b) :
    InsideSize h μ.β G b := by
  have hf := inside_size hh ht R
  rw [full_inside hh] at hf
  have hh' := norm_nonneg (μ.β • energy h + G)
  have hn := norm_nonneg (μ.β • energy h)
  have hl : ‖G‖ ≤ ‖μ.β • energy h + G‖ + ‖μ.β • energy h‖ := by
    simpa using norm_sub_le (μ.β • energy h + G) (μ.β • energy h)
  refine ⟨by linarith,by linarith,fun P => by linarith [inside_size hh ht P],?_⟩
  intro P
  apply (norm_add_le _ _).trans
  linarith [inside_size hh ht P]


end Barrier.Multi


