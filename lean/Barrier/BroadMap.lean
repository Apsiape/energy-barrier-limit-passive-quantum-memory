import Barrier.BroadGram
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

def rightMul (Z : Alg d) : Alg d →L[ℂ] Alg d :=
  (ContinuousLinearMap.mul ℂ (Alg d)).flip Z

def project (K : I → Alg d) (Z : Alg d) : Alg d →L[ℂ] Alg d :=
  (rightMul (Block.dual K Z)⁻¹).comp
    ((∑ i, revolveMap (K i)ᴴ).comp (rightMul Z))

theorem project_apply (K : I → Alg d) (Z M : Alg d) :
    project K Z M = Block.dual K (M*Z) * (Block.dual K Z)⁻¹ := by
  change (∑ i, revolveMap (K i)ᴴ) (M*Z) * (Block.dual K Z)⁻¹ = _
  rw [_root_.sum_apply,Block.dual]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (K i)ᴴ * (M*Z) * (K i)ᴴᴴ = _
  rw [conjTranspose_conjTranspose]

theorem dual_pd (hk : Discards P Q K) (hz : Z.PosDef) : (Block.dual K Z).PosDef := by
  rw [← Nested.adjoint_apply]
  exact Nested.feasible_pd (Nested.of_channel hk) hz

theorem dual_local (hk : Discards P Q K) (hq : Q ⊆ F) (hs : Supported d F Z) :
    Supported d F (Block.dual K Z) := by
  apply support_iff_miss.mpr
  intro x ht i j
  show _ * _ = _ * _
  rw [Block.dual,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := support_mono (hk.localOp a) hq
  exact (support_iff_miss.mp (support_prod (support_prod (support_adj ha) hs) ha) x ht i j).eq

theorem project_one (hk : Discards P Q K) (hz : Z.PosDef) : project K Z 1 = 1 := by
  rw [project_apply,Matrix.one_mul,inv_r (dual_pd hk hz).isUnit]

theorem project_range (hk : Discards P Q K) (hz : Z.PosDef) (M : Alg d) :
    Supported d Pᶜ (project K Z M) := by
  rw [project_apply]
  exact support_prod (hk.avoids _) (supported_inverse (hk.avoids _) (dual_pd hk hz).isUnit)

def legs (K : I → Alg d) (Z : Alg d) (i : I) := Z * K i * (Block.dual K Z)⁻¹

theorem legs_on (hk : Discards P Q K) (hz : Z.PosDef) (hq : Q ⊆ F)
    (hs : Supported d F Z) (i : I) : Supported d F (legs K Z i) :=
  support_prod (support_prod hs (support_mono (hk.localOp i) hq))
    (supported_inverse (dual_local hk hq hs) (dual_pd hk hz).isUnit)

theorem project_sum (K : I → Alg d) (Z M : Alg d) :
    project K Z M = ∑ i, (K i)ᴴ * M * legs K Z i := by
  simp only [project_apply,Block.dual,Matrix.sum_mul,legs,Matrix.mul_assoc]

theorem project_local (hk : Discards P Q K) (hz : Z.PosDef) (hq : Q ⊆ F)
    (hs : Supported d F Z) : ActsOn F (project K Z) :=
  ⟨I,_,fun i => (K i)ᴴ,legs K Z,fun i => support_adj (support_mono (hk.localOp i) hq),
    legs_on hk hz hq hs,project_sum K Z⟩

end Barrier.Broad


