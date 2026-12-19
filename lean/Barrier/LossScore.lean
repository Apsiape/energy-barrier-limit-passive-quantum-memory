import Barrier.NestedEndpoint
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

def loss (H W : Alg d) (k : ℕ) (Φ : ChannelSpace d) :=
  Real.log (cost H (Φ W) k) - Real.log (cost H W k)

theorem terminal_loss (ho : Optimal P Q H W k Φ) (hr : P ⊆ Q) (hh : H.IsHermitian)
    (hw : W.PosDef) (hk : 1 < k) :
    loss H W k Φ ≤ 4*(1/(2*(k:ℝ)))*‖H‖ := by
  have hp : 0 < (k:ℝ) := by positivity
  have ht := Real.log_le_log (cost_pos (ho.pd hw) H hp) (endpoint ho hr hh hw hk)
  rw [Real.log_mul (Real.exp_pos _).ne' (cost_pos hw H hp).ne',Real.log_exp] at ht
  exact sub_le_iff_le_add.mpr ht

theorem score_optimal (ho : Optimal P Q H W k Φ) (hw : W.PosDef) (hk : 1 < k)
    (hK : Discards P Q K) :
    score K (density H (Φ W) k) H (1/(2*(k:ℝ))) ^ 2 ≤
      (cost H (Φ W) k)⁻¹ * cost H W k := by
  have hb := ho.upper hw hk (of_channel hK)
  dsimp only at hb
  rw [adjoint_apply] at hb
  apply (channel_test (density_state (ho.pd hw) H hk) hw (by exact_mod_cast hk :
    1 < (k:ℝ)) K H).trans
  exact mul_le_mul_of_nonneg_right hb (Schatten.nonneg _ _)


end Barrier.Nested


