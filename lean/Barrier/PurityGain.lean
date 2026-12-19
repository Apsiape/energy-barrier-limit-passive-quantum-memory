import Barrier.Purity

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

def purityGap (X R : Op A) :=
  branchPurity X - 2 * overlap X R + mass X * hsSq R

theorem gap_formula {X R : Op A} (h : X.PosSemidef) (hr : State R) :
    0 ≤ purityGap X R ∧ (purityGap X R = 0 → X = mass X • R) := by
  obtain ⟨Y,hy,he⟩ := normalize_or h hr (t := mass X) rfl
  have hn : 0 ≤ mass X := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have hh : purityGap X R = mass X * hsSq (Y-R) := by
    have h1 : branchPurity X = mass X * hsSq Y := by
      rw [← purity_state hy,← purity_scale,he]
    have h2 : overlap X R = mass X * overlap Y R := by rw [← overlap_smul_left,he]
    unfold purityGap
    rw [h1,h2]
    change mass X * overlap Y Y - 2 * (mass X * overlap Y R) + mass X * overlap R R =
      mass X * overlap (Y-R) (Y-R)
    rw [overlap_sub_left,overlap_sub_right,overlap_sub_right,overlap_symm R Y]
    ring
  rw [hh]
  refine ⟨mul_nonneg hn (overlap_nonneg _),fun hz => ?_⟩
  rcases mul_eq_zero.mp hz with ha|hb
  · exact he.symm.trans (by rw [ha,zero_smul,zero_smul])
  · rw [sub_eq_zero.mp (hsSq_zero hb)] at he
    exact he.symm

theorem gap_sum (X : I → Op A) {R : Op A} (hr : State R) (hs : ∑ i, X i = R) :
    ∑ i, purityGap (X i) R = (∑ i, branchPurity (X i)) - branchPurity R := by
  have ha : ∑ i, overlap (X i) R = hsSq R := by
    unfold overlap
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,← Matrix.conjTranspose_sum,hs]
    rfl
  have hb : ∑ i, mass (X i) = 1 := by
    simp only [mass,← Complex.re_sum,← trace_sum,hs,hr.2,Complex.one_re]
  unfold purityGap
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ha,hb,purity_state hr]
  ring

def purityGain (P : POVM E) (X : Op (A × E)) :=
  (∑ w, branchPurity (steer X (P.effect w))) - branchPurity (dropR X)

theorem gain_nonneg {X : Op (A × E)} (h : State X) (P : POVM E) : 0 ≤ purityGain P X := by
  rw [purityGain,← gap_sum _ h.left (steer_sum X P)]
  exact Finset.sum_nonneg fun i _ => (gap_formula (steer_positive h.1 P i) h.left).1

theorem gain_scale (P : POVM E) (X : Op (A × E)) (t : ℝ) :
    purityGain P (t • X) = t * purityGain P X := by
  have he : dropR (t • X) = t • dropR X := QIT.ptrR_rsmul _ _
  simp only [purityGain,steer_scale,he,purity_scale,Finset.mul_sum,mul_sub]

theorem gain_continuous (P : POVM E) :
    ContinuousOn (purityGain (A := A) P) {X | State X} := by
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro w _
    have hc : Continuous (fun X : Op (A × E) => steer X (P.effect w)) := by
      apply continuous_matrix
      intro a b
      simp only [steer,of_apply]
      fun_prop
    exact purity_continuous.comp hc.continuousOn (fun _ h => steer_positive h.1 P w)
  · have hc : Continuous (dropR (A := A) (B := E)) := by
      apply continuous_matrix
      intro a b
      simp only [dropR,of_apply]
      fun_prop
    exact purity_continuous.comp hc.continuousOn (fun _ h => (State.left h).1)

end Barrier


