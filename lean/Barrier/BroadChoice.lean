import Barrier.BroadCancellation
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

theorem choose_floor (h : 0 < a) (hb : 0 ≤ b) : ∃ t : ℝ, 0 < t ∧ t*b ≤ a := by
  have hu : 0 < 1+b := by linarith
  exact ⟨a/(1+b),by positivity,(mul_le_mul_of_nonneg_left (by linarith : b ≤ 1+b)
    (by positivity : 0 ≤ a/(1+b))).trans_eq (div_mul_cancel₀ a hu.ne')⟩

theorem realize (hg : G.PosDef) (hu : Supported d F G)
    (hv : W.PosDef) (hs : Supported d F W) :
    ∃ Z, Z.PosDef ∧ Supported d F Z ∧ G * Z⁻¹ * G = W := by
  have hp : (G⁻¹ * W * G⁻¹).PosDef := by
    have he := hv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hg.inv.isUnit)
    rwa [hg.inv.isHermitian.eq] at he
  have ht := supported_inverse hu hg.isUnit
  refine ⟨_,hp.inv,supported_inverse (support_prod (support_prod ht hs) ht) hp.isUnit,?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hp.isUnit)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G G⁻¹,inv_r hg.isUnit,Matrix.one_mul,inv_l hg.isUnit,Matrix.mul_one]

theorem choose_input (hm : 1 < (k:ℝ)) (hg : G.PosDef) (hu : Supported d F G)
    (hn : 0 < sn (2*k) M) :
    ∃ Z, Z.PosDef ∧ Supported d F Z ∧ localGram F M k ≤ G * Z⁻¹ * G ∧
      sn k (G * Z⁻¹ * G) ≤ 2 * sn (2*k) M ^ 2 := by
  obtain ⟨t,ht,he⟩ := choose_floor (sq_pos_of_pos hn) (Schatten.nonneg k (1:Alg d))
  have hi : Supported d F (1:Alg d) :=
    support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
  have ha := local_psd F M k
  obtain ⟨Z,hz,hs,hZ⟩ := realize hg hu (perturb_pd ha ht)
    (support_add (local_supp F M k) (support_scalar hi t))
  refine ⟨Z,hz,hs,?_⟩
  rw [hZ,perturb]
  refine ⟨le_add_of_nonneg_right (PosDef.one.smul ht).posSemidef.nonneg,?_⟩
  apply (sn_add hm _ _).trans
  rw [sn_smul hm,abs_of_pos ht,local_size (by exact_mod_cast zero_lt_one.trans hm),two_mul (_ ^ 2)]
  exact add_le_add le_rfl he

end Barrier.Broad


