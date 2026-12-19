import Barrier.MeterScore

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

theorem concave_loss (P : POVM E) {n : ℕ} (p : Prior n)
    (φ : Fin n → Op (A × E)) (h : ∀ i, State (φ i)) :
    (∑ i, p.p i * (branchH (φ i) - remaining P (φ i))) ≤
      branchH (average p φ) - remaining P (average p φ) := by
  obtain ⟨V,hv,hr⟩ := P.meter_exists
  let f (X : Op (A × E)) := extend (fun Z => V * Z * Vᴴ) X
  let T (i) := joinLeft (f (φ i))
  let Y (i) := dropL (leftTwo (f (φ i)))
  have ht (i) : State (T i) := ((h i).extend_iso hv).joinLeft
  have hy (i) : State (Y i) := ((h i).extend_iso hv).pair.right
  have ha : State (average p φ) := by rw [← cq_dropL]; exact (cq_state p h).right
  have hm : f (average p φ) = average p (f ∘ φ) := by
    unfold f average
    simp only [Function.comp_apply,extend_iso,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.smul_mul,Matrix.mul_smul]
  have hb : joinLeft (f (average p φ)) = average p T := by
    rw [hm]
    ext a b
    simp [joinLeft,T,average,Matrix.sum_apply]
  have hc : dropL (leftTwo (f (average p φ))) = average p Y := by
    rw [hm]
    ext a b
    simp only [average,Y,leftTwo,dropR,dropL,of_apply,submatrix_apply,Function.comp_apply,
      Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum]
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hw : State (average p Y) := by rw [← cq_dropL]; exact (cq_state p hy).right
  simp_rw [meter_score P (h _) hv hr]
  rw [meter_score P ha hv hr]
  change (∑ i, p.p i * (conditional (T i) + branchH (Y i))) ≤
    conditional (joinLeft (f (average p φ))) + branchH (dropL (leftTwo (f (average p φ))))
  rw [hb,hc,hw.branchH_eq]
  simp only [(hy _).branchH_eq,mul_add,Finset.sum_add_distrib]
  exact add_le_add (conditional_mix p T ht).1 (H_concave p Y hy)

/-- Given the measurement answer on E, the ensemble information still
available on A is bounded by the information on AE before measurement. -/
theorem measured_holevo (P : POVM E) {X : I → Op (A × E)} (h : ∀ i, (X i).PosSemidef) :
    remaining P (∑ i, X i) - (∑ i, remaining P (X i)) ≤
      branchH (∑ i, X i) - ∑ i, branchH (X i) := by
  have hz : steer (0 : Op (A × E)) = fun _ => 0 := by
    funext M
    ext i j
    simp [steer]
  have hh := concave_sum (fun X => branchH X - remaining P X)
    (by simp [branchH_null,remaining,hz]) (fun X hx t => by
      rw [branchH_scale hx,remaining_scale P hx,mul_sub]) (fun _ p φ => concave_loss P p φ) h
  rw [Finset.sum_sub_distrib] at hh
  linarith

end Barrier


