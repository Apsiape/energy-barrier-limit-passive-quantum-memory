import Barrier.BroadMap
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

theorem mixed_square (K J : I → Alg d) (M N : Alg d) :
    ∑ i, (M*J i - K i*N)ᴴ * (M*J i - K i*N) =
      Block.dual J (Mᴴ*M) - (∑ i, (K i)ᴴ*M*J i)ᴴ*N -
      Nᴴ*(∑ i, (K i)ᴴ*M*J i) + Nᴴ*Block.dual K 1*N := by
  simp only [Block.dual,Matrix.sub_mul,Matrix.mul_sub,conjTranspose_sub,conjTranspose_sum,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc,
    Matrix.mul_one,Finset.sum_sub_distrib]
  abel

theorem mixed_schwarz (hk : Discards P Q K)
    (he : N = ∑ i, (K i)ᴴ*M*J i) : Nᴴ*N ≤ Block.dual J (Mᴴ*M) := by
  have hh : 0 ≤ ∑ i, (M*J i - K i*N)ᴴ * (M*J i - K i*N) :=
    Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self _).nonneg
  rw [mixed_square,← he,hk.unital,Matrix.mul_one,sub_add_cancel] at hh
  exact sub_nonneg.mp hh

def dressed (K : I → Alg d) (Z G : Alg d) (i : I) := G⁻¹ * legs K Z i * G

theorem project_schwarz (hk : Discards P Q K) (hg : G.PosDef) (Z M : Alg d) :
    (project K Z M * G)ᴴ * (project K Z M * G) ≤
      Block.dual (dressed K Z G) ((M*G)ᴴ*(M*G)) := by
  apply mixed_schwarz hk
  rw [project_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dressed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G G⁻¹,inv_r hg.isUnit,Matrix.one_mul]

theorem dressed_on (hk : Discards P Q K) (hz : Z.PosDef) (hq : Q ⊆ F)
    (hs : Supported d F Z) (hg : G.PosDef) (hu : Supported d F G) (i : I) :
    Supported d F (dressed K Z G i) :=
  support_prod (support_prod (supported_inverse hu hg.isUnit) (legs_on hk hz hq hs i)) hu

end Barrier.Broad


