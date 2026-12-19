import Barrier.BroadSchwarz
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Broad
open Idle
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
variable {Z : Alg d} {F : Finset S}

theorem cancel_legs (hk : Discards P Q K) (hz : Z.PosDef) :
    Block.dual (legs K Z) Z⁻¹ = (Block.dual K Z)⁻¹ := by
  have hd := dual_pd hk hz
  have he : Block.dual (legs K Z) Z⁻¹ =
      (Block.dual K Z)⁻¹ * Block.dual K Z * (Block.dual K Z)⁻¹ := by
    conv_rhs => arg 1; arg 2; rw [Block.dual]
    rw [Block.dual,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [legs,conjTranspose_mul,hz.isHermitian.eq,hd.inv.isHermitian.eq,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z⁻¹ Z,inv_l hz.isUnit,Matrix.one_mul]
  rw [he,inv_l hd.isUnit,Matrix.one_mul]

theorem dressed_cancel (hk : Discards P Q K) (hz : Z.PosDef) (hg : G.PosDef) :
    Block.dual (dressed K Z G) (G * Z⁻¹ * G) = G * (Block.dual K Z)⁻¹ * G := by
  rw [← cancel_legs hk hz]
  rw [Block.dual,Block.dual,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dressed,conjTranspose_mul,hg.inv.isHermitian.eq,hg.isHermitian.eq,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G⁻¹ G,inv_l hg.isUnit,Matrix.one_mul,
    ← Matrix.mul_assoc G G⁻¹,inv_r hg.isUnit,Matrix.one_mul]

theorem input_cost (hk : Discards P Q K) (hz : Z.PosDef) (hq : Q ⊆ F)
    (hs : Supported d F Z) (hg : G.PosDef) (hu : Supported d F G)
    (hm : 1 < (k:ℝ)) (hl : localGram F (M*G) k ≤ G * Z⁻¹ * G) :
    sn (2*k) (project K Z M * G) ^ 2 ≤ sn k (G * (Block.dual K Z)⁻¹ * G) := by
  have hp : 0 < k := by exact_mod_cast zero_lt_one.trans hm
  rw [← gram_size hp,← dressed_cancel hk hz hg]
  apply (sn_le_pair hm (posSemidef_conjTranspose_mul_self _) (project_schwarz hk hg Z M)).trans
  apply (local_bound hm (dressed_on hk hz hq hs hg hu) (M*G)).trans
  apply sn_le_pair hm _ (pull_mono (dressed K Z G) hl)
  exact nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ =>
    ((local_psd _ _ _).conjTranspose_mul_mul_same _).nonneg)

end Barrier.Broad


