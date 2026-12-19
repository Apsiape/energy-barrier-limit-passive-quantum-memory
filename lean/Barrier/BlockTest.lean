import Barrier.LossIterate
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

/-- The two inputs for each adjacent pair, separated from the choice of levels. -/
def PairBound (P Q : Finset S) (H W : Alg d) (k : ℕ) (Φ Ψ : ChannelSpace d) :=
  ∃ (I : Type) (_ : Fintype I) (K : I → Alg d) (a : ℝ), Discards P Q K ∧
    a ≤ k * Real.log (cost H (Ψ W) k / cost H (Φ W) k) + 1 ∧
    let s := 1/(2*(k:ℝ))
    Real.exp (-(1-2*s)*a/2-8) < score K (density H (Φ W) k) H s

theorem block_test (hh : H.IsHermitian) (hw : W.PosDef) (hk : 1 < k)
    (A : ℕ → Finset S) (j : ℕ) (hs : ∀ i, A i ⊆ Q) (hr : ∀ i < j, A i ⊆ A (i+1))
    (hb : 0 < b) (hn : 4*(1/(2*(k:ℝ)))*‖H‖ ≤ b) (hj : ((k:ℝ)+1)*Real.log b ≤ j)
    (he : ∀ i < j, ∀ Φ Ψ, Optimal (A i) Q H W k Φ → Optimal (A (i+1)) Q H W k Ψ →
      PairBound (A i) Q H W k Φ Ψ) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d),
      Discards (A 0) Q K ∧ cost H (Block.dual K W) k ≤ Real.exp 18 * cost H W k := by
  choose Φ hΦ using fun i => optimum (hs i) H hw hk
  have hp : 0 < (k:ℝ) := by positivity
  have hl : loss H W k (Φ 0) ≤ 18 := by
    apply uniform_loss (y := fun i => loss H W k (Φ i)) hp j hb hj
      ((terminal_loss (hΦ j) (hs j) hh hw hk).trans hn)
    intro i hi
    obtain ⟨I,hI,K,a,hK,ha,hc⟩ := he i hi _ _ (hΦ i) (hΦ (i+1))
    exact loss_step (hΦ i) (hΦ (i+1)) hw hk (hr i hi) hK ha hc
  obtain ⟨I,hI,K,hK,hk'⟩ := to_channel (hΦ 0).feasible
  refine ⟨I,hI,K,hK,?_⟩
  rw [← adjoint_apply,hk',← Real.log_le_log_iff (cost_pos ((hΦ 0).pd hw) H hp)
    (mul_pos (Real.exp_pos _) (cost_pos hw H hp)),Real.log_mul (Real.exp_pos _).ne'
      (cost_pos hw H hp).ne',Real.log_exp]
  exact sub_le_iff_le_add.mp hl

end Barrier.Nested


