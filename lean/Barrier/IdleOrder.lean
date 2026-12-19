import Barrier.IdleDual
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Idle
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
open Complex.HadamardThreeLines

theorem sn_le_pair (hm : 1 < m) (hx : X.PosSemidef) (he : X ≤ Y) : sn m X ≤ sn m Y := by
  have hp := zero_lt_one.trans hm
  have hq := Real.HolderConjugate.conjExponent hm
  have hs : 0 ≤ 1-1/m := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  let T := positivePower (positivePower X m) (1-1/m)
  have ht : T.PosSemidef := pp_nonneg (pp_nonneg hx hp.le) hs
  have hw : sn (Real.conjExponent m) T = sn m X ^ (m-1) :=
    witness_size hx hq (pp_nonneg hx hp.le) rfl
  rcases (Schatten.nonneg m X).eq_or_lt with hz|hz
  · exact hz.ge.trans (Schatten.nonneg _ _)
  have hu := (mass_mono he ht.nonneg).trans ((Complex.re_le_norm _).trans (trace_holder hq _ _))
  rw [hw,show (trace (X*T)).re = sn m X ^ m from pair_witness hm hx,
    show sn m X ^ m = sn m X * sn m X ^ (m-1) by
      rw [mul_comm,← Real.rpow_add_one hz.ne',sub_add_cancel]] at hu
  exact le_of_mul_le_mul_right hu (Real.rpow_pos_of_pos hz _)

end Barrier.Idle


