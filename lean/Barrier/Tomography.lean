import Barrier.ReduceSampling

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Separate arbitrary complex matrices by the probabilities of a
single finite POVM. Hermiticity of the tested matrix is unnecessary. -/
def Informative (P : POVM A) :=
  ∀ X : Op A, (∀ w, trace (P.effect w * X) = 0) → X = 0

theorem complete_positive_list {R : I → Op A} (h : ∀ i, (R i).PosSemidef)
    (hs : ∀ X : Op A, (∀ i, trace (R i * X) = 0) → X = 0) :
    ∃ P : POVM A, Informative P := by
  let T := ∑ i, R i
  let c := (1+‖T‖)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have ht : T.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => h i)
  have hu : T ≤ ‖T‖ • (1 : Op A) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self T ht.isHermitian
  have hw : c • T ≤ (1 : Op A) := by
    apply (smul_le_smul_of_nonneg_left hu hc.le).trans
    rw [smul_smul]
    apply smul_le_of_le_one_left (by simp)
    rw [show c = (1+‖T‖)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
    linarith
  let M (i : Option I) := i.elim (1-c • T) (fun j => c • R j)
  have hm (i) : (M i).PosSemidef := by
    cases i
    · exact (sub_nonneg.mpr hw).posSemidef
    · exact (smul_nonneg hc.le (h _).nonneg).posSemidef
  let e := (Fintype.equivFin (Option I)).symm
  have he : ∑ i, M (e i) = 1 := by
    rw [e.sum_comp M,Fintype.sum_option]
    change 1-c • T + (∑ i, c • R i) = 1
    rw [← Finset.smul_sum,sub_add_cancel]
  let P : POVM A := ⟨_,fun i => M (e i),fun i => hm _,he⟩
  refine ⟨P,fun X hx => hs X (fun i => ?_)⟩
  have hh := hx (e.symm (some i))
  change trace (M (e (e.symm (some i))) * X) = 0 at hh
  rw [e.apply_symm_apply] at hh
  change trace ((c • R i) * X) = 0 at hh
  rw [Matrix.smul_mul,trace_smul,Complex.real_smul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hc.ne')

def phaseTest (i j : A) (z : ℂ) : Op A :=
  (1 + Matrix.single i j z)ᴴ * (1 + Matrix.single i j z)

theorem phase_difference (i j : A) (z : ℂ) (X : Op A) :
    trace (phaseTest i j z * X) - trace (phaseTest i j (-z) * X) =
      2 * (z * X j i + star z * X i j) := by
  let U := Matrix.single i j z
  have he : phaseTest i j z - phaseTest i j (-z) = (U + Uᴴ) + (U + Uᴴ) := by
    have h : Matrix.single i j (-z) = -U := by
      ext a b
      simp [U,Matrix.single_apply]
      split <;> simp
    unfold phaseTest
    rw [h,conjTranspose_add,conjTranspose_add,conjTranspose_one,conjTranspose_neg]
    unfold U
    noncomm_ring
  rw [← trace_sub,← Matrix.sub_mul,he]
  simp only [U,Matrix.add_mul,trace_add,conjTranspose_single,trace_single_mul,smul_eq_mul,two_mul]

theorem informative_exists (A : Type) [Fintype A] [DecidableEq A] :
    ∃ P : POVM A, Informative P := by
  let z (x : Bool × Bool) : ℂ :=
    (if x.1 then (1:ℂ) else -1) * (if x.2 then Complex.I else 1)
  let R (i : A × A × Bool × Bool) := phaseTest i.1 i.2.1 (z i.2.2)
  apply complete_positive_list (R := R) (fun _ => posSemidef_conjTranspose_mul_self _)
  intro X hx
  ext i j
  have h (b : Bool) : (if b then Complex.I else 1) * X i j +
      star (if b then Complex.I else 1) * X j i = 0 := by
    have hh := phase_difference j i (if b then Complex.I else 1) X
    have hp := hx (j,i,true,b)
    have hn := hx (j,i,false,b)
    simp only [R,z,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] at hp hn
    rw [hp,hn,sub_zero,eq_comm,mul_eq_zero] at hh
    exact hh.resolve_left (by norm_num)
  have h₁ := h false
  have h₂ := h true
  simp at h₁ h₂
  rw [Matrix.zero_apply]
  have he : Complex.I * (X i j - X j i) = 0 := by linear_combination h₂
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)
  linear_combination h₁ / 2 + hd / 2

end Barrier


