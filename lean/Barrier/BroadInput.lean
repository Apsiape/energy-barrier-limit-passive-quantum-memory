import Barrier.BroadChoice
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

/-- Inverse moment test needed only on the active block. -/
def TestBound (P Q F : Finset S) (G : Alg d) (k : ℕ) (a : ℝ) : Prop :=
  ∀ Z : Alg d, Z.PosDef → Supported d F Z →
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d), Discards P Q K ∧
      sn k (G * (Block.dual K Z)⁻¹ * G) ≤ a * sn k (G * Z⁻¹ * G)

/-- Matrix estimate with a map selected for the particular input. -/
def Single (P Q F : Finset S) (G : Alg d) (p c : ℝ) : Prop :=
  ∀ M : Alg d, ∃ Λ : Alg d →L[ℂ] Alg d, ActsOn F Λ ∧
    (∀ N, Supported d Pᶜ (Λ N)) ∧ (∀ N, Supported d Qᶜ N → Λ N = N) ∧
    sn p (Λ M * G) ≤ c * sn p (M * G)

theorem project_fixed (hk : Discards P Q K) (hz : Z.PosDef)
    (hx : Supported d Qᶜ M) : project K Z M = M := by
  have he : Block.dual K (M*Z) = M * Block.dual K Z := by
    rw [Block.dual,Block.dual,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc,(commute_outside (support_adj (hk.localOp i)) hx).eq]
    simp only [Matrix.mul_assoc]
  rw [project_apply,he,Matrix.mul_assoc,inv_r (dual_pd hk hz).isUnit,Matrix.mul_one]

theorem single (hm : 1 < (k:ℝ)) (hg : G.PosDef) (hu : Supported d F G)
    (hq : Q ⊆ F) (ha : 0 ≤ a) (h : TestBound P Q F G k a) :
    Single P Q F G (2*k) (Real.sqrt (2*a)) := by
  intro M
  have hp : 1 < 2*(k:ℝ) := by linarith
  rcases (Schatten.nonneg (2*k) (M*G)).eq_or_lt with h₀|h₀
  · have he : M = 0 := hg.isUnit.mul_right_cancel (by
      rw [Matrix.zero_mul]
      exact norm_eq_zero.mp (le_antisymm
        ((op_le_sn (zero_lt_one.trans hp) _).trans h₀.ge) (norm_nonneg _)))
    have hi : Supported d F (1:Alg d) :=
      support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
    obtain ⟨I,hI,K,hk,_⟩ := h 1 PosDef.one hi
    refine ⟨project K 1,project_local hk PosDef.one hq hi,
      project_range hk PosDef.one,fun _ hx => project_fixed hk PosDef.one hx,?_⟩
    rw [he,map_zero,Matrix.zero_mul,sn_zero hp,mul_zero]
  obtain ⟨Z,hz,hs,hl,he⟩ := choose_input hm hg hu h₀
  obtain ⟨I,hI,K,hk,ht⟩ := h Z hz hs
  refine ⟨project K Z,project_local hk hz hq hs,project_range hk hz,
    fun _ hx => project_fixed hk hz hx,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Schatten.nonneg _ _))
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm 2 a,mul_assoc]
  exact (input_cost hk hz hq hs hg hu hm hl).trans (ht.trans (mul_le_mul_of_nonneg_left he ha))

end Barrier.Broad


