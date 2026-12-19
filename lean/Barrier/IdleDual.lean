import Barrier.IdleWitness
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

theorem sum_form (K : I → Alg d) (η ξ : Alg d) (p : ℝ) :
    (trace (Block.dual K (positivePower η p) * positivePower ξ (1-p))).re =
      ∑ i, form η ξ (K i) p := by
  simp only [Block.dual,Matrix.sum_mul,trace_sum,Complex.re_sum,form]

theorem partial_bound (hη : η.PosSemidef) (hm : 1 < m) (hK : ∀ i, Supported d Pᶜ (K i))
    (X : Alg d) (hx : X.PosSemidef) (he : X = Block.dual K (positivePower η (1/m))) :
    sn m X ^ m ≤ sn m (Block.dual K (positivePower (averageOut P η) (1/m))) *
      sn m X ^ (m-1) := by
  have hp := zero_lt_one.trans hm
  have hz : 1/m ∈ Icc (0:ℝ) 1 :=
    ⟨(one_div_pos.mpr hp).le,(div_le_iff₀ hp).mpr (by linarith)⟩
  have hu := pp_nonneg hx hp.le
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => idle_form hη hu (hK i) hz
  rw [← sum_form,← sum_form,← he,pair_witness hm hx] at ht
  have hq := Real.HolderConjugate.conjExponent hm
  apply ht.trans
  apply (Complex.re_le_norm _).trans
  apply (trace_holder hq _ _).trans_eq
  rw [witness_size hx hq (avg_psd P hu) (avg_trace P _)]

/-- The idle-system inequality in normalized conditional-expectation form. -/
theorem partial_system (hη : η.PosSemidef) (hm : 1 < m) (hK : ∀ i, Supported d Pᶜ (K i)) :
    sn m (Block.dual K (positivePower η (1/m))) ≤
      sn m (Block.dual K (positivePower (averageOut P η) (1/m))) := by
  have hp := zero_lt_one.trans hm
  let X := Block.dual K (positivePower η (1/m))
  have hx : X.PosSemidef := nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun _ _ =>
      ((pp_nonneg hη (one_div_pos.mpr hp).le).conjTranspose_mul_mul_same _).nonneg)
  rcases (Schatten.nonneg m X).eq_or_lt with hz|hz
  · exact hz.ge.trans (Schatten.nonneg _ _)
  have hu := partial_bound hη hm hK X hx rfl
  rw [show sn m X ^ m = sn m X * sn m X ^ (m-1) by
    rw [mul_comm,← Real.rpow_add_one hz.ne',sub_add_cancel]] at hu
  exact le_of_mul_le_mul_right hu (Real.rpow_pos_of_pos hz _)

end Barrier.Idle


