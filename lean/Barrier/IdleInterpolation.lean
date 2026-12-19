import Barrier.IdleStrip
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

theorem pair_contract (hη : η.PosDef) (hξ : ξ.PosDef) (hm : Supported d Pᶜ M)
    (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    hs (liftPair P η ξ M z) ≤ hs M := by
  rcases (hs_nn M).eq_or_lt with he | he
  · have hm' : M = 0 := by
      have ht := hs_sq M
      rw [← he,zero_pow (by decide : 2 ≠ 0)] at ht
      exact Barrier.hsSq_zero ht.symm
    simp [hm',liftPair]
  have ht := strip_max (pair_diff P η ξ M).diffContOnCl (pair_bounded P η ξ M) he
    (fun z hz => by rw [vecHS_norm]; exact pair_edge hη hξ hm hz) hz
  rwa [vecHS_norm] at ht

theorem pair_transport (hη : η.PosDef) (hξ : ξ.PosDef) (hw : Supported d Pᶜ W)
    (hs : s ∈ Icc (0:ℝ) (1/2)) :
    hsSq (mpow η s * W * mpow ξ (1/2-(s:ℂ))) ≤
    hsSq (mpow (averageOut P η) s * W * mpow (averageOut P ξ) (1/2-(s:ℂ))) := by
  let z := (s:ℂ)
  let M := mpow (averageOut P η) z * W * mpow (averageOut P ξ) (1/2-z)
  have hm : Supported d Pᶜ M := support_prod
    (support_prod (power_support (avg_support _ _) _) hw) (power_support (avg_support _ _) _)
  have he : liftPair P η ξ M z = mpow η z * W * mpow ξ (1/2-z) := by
    simp only [liftPair,tilt,tiltR,M,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mpow _ (-z)),← mpow_add,neg_add_cancel,
      ← Matrix.mul_assoc (mpow _ (1/2-z)) (mpow _ (-(1/2-z))),
      ← mpow_add,add_neg_cancel]
    simp only [mpow,flow_zero,Matrix.one_mul]
  have ht := pair_contract (z := z) hη hξ hm hs
  rw [he] at ht
  have h := pow_le_pow_left₀ (hs_nn _) ht 2
  rwa [hs_sq,hs_sq] at h

end Barrier.Idle


