import Barrier.RecoverWitness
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

variable {δ : ℝ}


def white (A : Type) [Fintype A] [DecidableEq A] : Op A :=
  (Fintype.card A : ℝ)⁻¹ • (1:Op A)

def dust (ρ : Op A) (δ : ℝ) := (1-δ) • ρ + δ • white A

theorem white_state (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    State (white A) := by
  have hc : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨PosSemidef.one.smul (by positivity),?_⟩
  rw [white,trace_smul,trace_one,Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ hc

theorem dust_state (h : State ρ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    State (dust ρ δ) := by
  have := h.inhabited
  have hs := white_state A
  refine ⟨(h.1.smul (sub_nonneg.mpr hδ')).add (hs.1.smul hδ),?_⟩
  rw [dust,trace_add,trace_smul,trace_smul,h.2,hs.2,← add_smul,sub_add_cancel,one_smul]

theorem dust_entropy (h : State ρ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (1-δ)*Barrier.H ρ ≤ Barrier.H (dust ρ δ) := by
  have := h.inhabited
  let w : Prior 2 := ⟨![1-δ,δ],by
    intro i
    fin_cases i <;> simp [hδ,sub_nonneg.mpr hδ'],by simp [Fin.sum_univ_two]⟩
  let r : Fin 2 → Op A := ![ρ,white A]
  have hr (i) : State (r i) := by fin_cases i <;> [exact h; exact white_state _]
  have he := H_concave w r hr
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at he
  exact (le_add_of_nonneg_right (mul_nonneg hδ (white_state A).entropy_nonneg)).trans he


end Barrier.Multi


