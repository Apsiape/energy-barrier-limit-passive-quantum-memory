import Barrier.ShellBounds
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {Z : Finset S} {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def liveBound (μ : Micro) (n : ℕ) (w ε : ℝ) :=
  4*(sepConstant * size μ n^2 * tail μ n w^(1/32:ℝ)) + 4*ε

theorem inner_bound
    (hh : Physical μ L periodic loc h R) (hρ : State ρ) (hσ : State σ)
    (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (a : Register d X A) (b : Register d (gap X Y) B)
    (c : Register d (gap Y Z) C) (f : Register d Zᶜ (D × E))
    (hz : Z ⊆ R) (hn : Z.card ≤ n) (hv : variation ρ σ ≤ u)
    (hi : info σ h₁ ≤ tail μ n w) (hj : info σ h₂ ≤ tail μ n w) :
    fOne (leftTwo (ends (ends (triple h₁ h₂ a b c f ρ)))) ≤ liveBound μ n w u := by
  have h₃ := (triple_info h₁ h₂ a b c f hρ).1
  have h₄ := (triple_info h₁ h₂ a b c f hσ).1
  have hv' : variation (triple h₁ h₂ a b c f ρ) (triple h₁ h₂ a b c f σ) ≤ u := by
    unfold triple Register.group
    rwa [variation_relabel]
  have hh' := (Classical.choose_spec two_cut_bound).2 h₁ h₂ a b c f hσ
  have hs := record_le hh h₁ h₂ a b c hz hn
  have ha := sepConstant_pos
  have hb := record_nn A B C
  have hc := info_nn hσ h₁
  have hd := info_nn hσ h₂
  have he := tail_nn μ n w
  apply (fOne_trim h₃.outer.outer).trans
  apply (fOne_transfer h₃ h₄).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ) ≤ 4))).trans
  calc
    _ ≤ 2 * (sepConstant * size μ n^2 *
        (tail μ n w ^ (1/32:ℝ) + tail μ n w ^ (1/32:ℝ))) + 4*u := by
      change 2*(sepConstant * _ * _) + _ ≤ _
      gcongr
    _ = _ := by unfold liveBound; ring

end Barrier.Shell


