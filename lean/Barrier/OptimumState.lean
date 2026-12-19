import Barrier.Optimum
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

def base (H W : Alg d) (k : ℕ) :=
  (cost H W k)⁻¹ • (test H W (1/(2*(k:ℝ))))⁻¹

def density (H W : Alg d) (k : ℕ) := base H W k ^ k

def scaled (H W : Alg d) (k : ℕ) := cost H W k • W

theorem base_pd (hw : W.PosDef) (H : Alg d) (hk : 0 < k) : (base H W k).PosDef :=
  (test_pd hw H _).inv.smul (inv_pos.mpr (cost_pos hw H (by positivity : (0:ℝ) < k)))

theorem density_pd (hw : W.PosDef) (H : Alg d) (hk : 0 < k) : (density H W k).PosDef := by
  have ht := base_pd hw H hk
  exact (show IsStrictlyPositive (base H W k ^ k) from
    ⟨(ht.posSemidef.pow _).nonneg,ht.isUnit.pow _⟩).posDef

theorem base_norm (hw : W.PosDef) (H : Alg d) (hk : 1 < k) : sn k (base H W k) = 1 := by
  have ht : 1 < (k:ℝ) := by exact_mod_cast hk
  have hc := cost_pos hw H (zero_lt_one.trans ht)
  rw [base,sn_smul ht,abs_of_pos (inv_pos.mpr hc)]
  exact inv_mul_cancel₀ hc.ne'

theorem density_state (hw : W.PosDef) (H : Alg d) (hk : 1 < k) : State (density H W k) :=
  sn_state (by omega) (base_pd hw H (by omega)).posSemidef (base_norm hw H hk)

theorem base_cancel (hw : W.PosDef) (H : Alg d) :
    base H W k * test H W (1/(2*(k:ℝ))) = (cost H W k)⁻¹ • (1:Alg d) := by
  rw [base,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (test_pd hw H _).isUnit)]

theorem density_power (hw : W.PosDef) (H : Alg d) (hk : 0 < k) :
    positivePower (density H W k) (1+2*(1/(2*(k:ℝ)))) = base H W k ^ (k+1) := by
  have ht := (base_pd hw H hk).posSemidef
  have hp : 0 < (k:ℝ) := by positivity
  rw [density,← pp_nat ht,pp_mul ht hp.le (by positivity),
    show (k:ℝ)*(1+2*(1/(2*k))) = ↑(k+1:ℕ) by push_cast; field_simp,
    pp_nat ht]

end Barrier.Nested


