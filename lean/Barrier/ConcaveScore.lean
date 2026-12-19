import Barrier.Selected

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Entropy contribution of a possibly null outcome. -/
def branchH (X : Op A) := H X - Real.negMulLog (mass X)

theorem H_null : H (0 : Op A) = 0 := by
  simpa using H_scale (Matrix.isHermitian_zero (n := A) (α := ℂ)) (0:ℝ)

theorem branchH_null : branchH (0 : Op A) = 0 := by
  simp [branchH,H_null,mass]

theorem branchH_scale {X : Op A} (h : X.PosSemidef) (t : ℝ) :
    branchH (t • X) = t * branchH X := by
  rw [branchH,branchH,H_scale h.isHermitian,mass,mass,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Real.negMulLog_mul]
  ring

theorem State.branchH_eq {X : Op A} (h : State X) : branchH X = H X := by
  simp [branchH,mass,h.2]

theorem mass_pos_or_zero {X : Op A} (h : X.PosSemidef) : 0 < mass X ∨ X = 0 := by
  obtain ⟨hn,he⟩ := Complex.nonneg_iff.mp h.trace_nonneg
  exact hn.eq_or_lt.symm.imp_right fun hr =>
    h.trace_eq_zero_iff.mp (Complex.ext hr.symm he.symm)

theorem unscale_state {X : Op A} (h : X.PosSemidef) (hp : 0 < mass X) :
    State ((mass X)⁻¹ • X) := by
  have ht : trace X = (mass X : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
  refine ⟨(smul_nonneg (inv_nonneg.mpr hp.le) h.nonneg).posSemidef,?_⟩
  rw [trace_smul,Complex.real_smul,ht,Complex.ofReal_inv,
    inv_mul_cancel₀ (by exact_mod_cast hp.ne')]

theorem normalize_list {X : I → Op A} (h : ∀ i, (X i).PosSemidef)
    (hs : State (∑ i, X i)) :
    ∃ (p : Prior (Fintype.card I)) (φ : Fin (Fintype.card I) → Op A),
      (∀ k, State (φ k)) ∧ (∀ k, p.p k • φ k = X ((Fintype.equivFin I).symm k)) ∧
        average p φ = ∑ i, X i := by
  let e := (Fintype.equivFin I).symm
  let p (k) := mass (X (e k))
  have hn (k) : 0 ≤ p k := (Complex.nonneg_iff.mp (h _).trace_nonneg).1
  have ht : ∑ k, p k = 1 := by
    unfold p
    rw [e.sum_comp (fun i => mass (X i))]
    simp only [mass,← Complex.re_sum,← trace_sum,hs.2,Complex.one_re]
  choose φ hφ he using fun k => normalize_or (h (e k)) hs (t := p k) rfl
  refine ⟨⟨p,hn,ht⟩,φ,hφ,he,?_⟩
  change (∑ k, p k • φ k) = _
  simp_rw [he]
  exact e.sum_comp X

theorem concave_sum (f : Op A → ℝ) (h0 : f 0 = 0)
    (hl : ∀ X : Op A, X.PosSemidef → ∀ t : ℝ, f (t • X) = t * f X)
    (hc : ∀ n (p : Prior n) (φ : Fin n → Op A), (∀ i, State (φ i)) →
      (∑ i, p.p i * f (φ i)) ≤ f (average p φ))
    {X : I → Op A} (h : ∀ i, (X i).PosSemidef) :
    ∑ i, f (X i) ≤ f (∑ i, X i) := by
  let T := ∑ i, X i
  have ht : T.PosSemidef := Matrix.posSemidef_sum _ fun i _ => h i
  rcases mass_pos_or_zero ht with hp|hz
  · let c := (mass T)⁻¹
    have hX : ∀ i, (c • X i).PosSemidef :=
      fun i => (smul_nonneg (inv_nonneg.mpr hp.le) (h i).nonneg).posSemidef
    have hs : State (∑ i, c • X i) := by
      rw [← Finset.smul_sum]
      exact unscale_state ht hp
    obtain ⟨p,φ,hφ,he,ha⟩ := normalize_list hX hs
    have hm := hc _ p φ hφ
    rw [ha,← Finset.smul_sum,hl _ ht] at hm
    simp_rw [← hl _ (hφ _).1,he,hl _ (h _)] at hm
    rw [← Finset.mul_sum,(Fintype.equivFin I).symm.sum_comp (fun i => f (X i))] at hm
    exact le_of_mul_le_mul_left hm (inv_pos.mpr hp)
  · have he (i) : X i = 0 :=
      le_antisymm ((Finset.single_le_sum (f := X) (fun j _ => (h j).nonneg)
        (Finset.mem_univ i)).trans_eq hz) (h i).nonneg
    simp [he,h0]

end Barrier


