import Barrier.RegularCap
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

theorem smooth_test (hk : 1 < k) (hw : 0 ≤ t) (hr : 0 ≤ r)
    (hg : G.IsHermitian) (hl : L.IsHermitian) (hi : G*L = 1) (hj : L*G = 1)
    (hg' : ‖G‖ ≤ Real.exp r) (hl' : ‖L‖ ≤ Real.exp r)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp r)
    (hm : M.PosDef) (hn : sn k M = 1)
    (hs : Supported d Pᶜ N) (he : M = G*N*G) :
    ∃ (a : ℝ) (B Y : Alg d), 0 < a ∧ Real.log a ≤ Real.exp (-t) ∧
      B.PosDef ∧ State (B^k) ∧ M ≤ a • B ∧ Supported d Pᶜ Y ∧ B = G*Y*G ∧
      ‖QIT.mlog B‖ ≤ t+8*r+1 := by
  have := config_ne d
  let Z := small r t • (1:Alg d)
  let D := M + G*Z*G
  have hz : 0 ≤ Z := smul_nonneg (Real.exp_pos _).le zero_le_one
  have hp : M ≤ D := le_add_of_nonneg_right (by
    have ht := (hz.posSemidef.mul_mul_conjTranspose_same G).nonneg
    rwa [hg.eq] at ht)
  have hD := hm.isStrictlyPositive.of_le hp
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  let a := sn k D
  obtain ⟨ha,ha',hv⟩ := small_log hk' hw hr hD.posDef
    (small_cap hk' hg' hd hn t) (small_floor hg hl hi hj hl' hm.posSemidef _)
  have hB := hD.smul (inv_pos.mpr ha)
  refine ⟨a,a⁻¹ • D,a⁻¹ • (N+Z),ha,ha',hB.posDef,?_,?_,?_,?_,hv⟩
  · apply sn_state (by omega) hB.nonneg.posSemidef
    rw [sn_smul hk',abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  · rwa [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · exact support_scalar (support_add hs (support_scalar
      (support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _) _)) _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,← he]

end Barrier.Nested


