import Barrier.SmoothChannel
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


theorem norm_charge (hk : Discards P Q K) (hM : Cap M (2*b)) (hN : Cap N (2*b))
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp b) :
    ‖transport K M N 1‖ ≤ Real.exp (9*b) := by
  apply (transport_norm hk M N).trans
  have he : Real.exp (9*b) = Real.exp (2*b)^2*(Real.exp (2*b)^2*Real.exp b) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast
    ring_nf
  rw [he]
  unfold Cap at hM hN
  gcongr

theorem output_order (hk : Discards P Q K) (hM : Cap M (2*b)) (hN : Cap N (2*b))
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp b) (he : H ≤ G + dose b • (1:Alg d)) :
    transport K M N H ≤ transport K M N G + Real.exp (-23*b) • (1:Alg d) := by
  have hu := (transport_pos K M N PosSemidef.one).isHermitian
  have hv := herm_order hu (norm_charge hk hM hN hd)
  apply (transport_le K M N he).trans
  apply add_le_add le_rfl
  apply (smul_le_smul_of_nonneg_left hv (show 0 ≤ dose b from (Real.exp_pos _).le)).trans_eq
  rw [dose,smul_smul,← Real.exp_add,show -32*b+9*b = -23*b by ring]


end Barrier.Multi


