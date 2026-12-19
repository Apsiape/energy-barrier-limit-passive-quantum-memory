import Barrier.SampleSteps

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


def permWeight (N : ℕ) := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹

theorem permWeight_pos (N : ℕ) : 0 < permWeight N := by
  unfold permWeight
  positivity

theorem permWeight_sum (N : ℕ) : ∑ _ : Equiv.Perm (Fin N), permWeight N = 1 := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,permWeight,mul_inv_cancel₀ (by positivity)]

def averageOrders (X : J → Op (Fin N → A)) (p : Equiv.Perm (Fin N) × J) :=
  permWeight N • reorder (X p.2) p.1

theorem averageOrders_pos {X : J → Op (Fin N → A)} (hx : ∀ z, (X z).PosSemidef)
    (p : Equiv.Perm (Fin N) × J) : (averageOrders X p).PosSemidef :=
  (smul_nonneg (permWeight_pos N).le ((hx _).submatrix (permRow A p.1)).nonneg).posSemidef

theorem averageOrders_state {X : J → Op (Fin N → A)} (hx : ∀ z, (X z).PosSemidef)
    (hs : State (∑ z, X z)) : State (∑ p, averageOrders X p) := by
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => averageOrders_pos hx i),?_⟩
  rw [Fintype.sum_prod_type]
  have ht (e : Equiv.Perm (Fin N)) : trace (∑ z, averageOrders X (e,z)) =
      (permWeight N : ℂ) := by
    simp only [averageOrders,reorder,trace_sum,trace_smul,QIT.trace_submatrix_equiv']
    rw [← Finset.smul_sum,← trace_sum,hs.2,Complex.real_smul,mul_one]
  rw [trace_sum]
  simp_rw [ht]
  exact_mod_cast permWeight_sum N

theorem averageOrders_symm (X : J → Op (Fin N → A)) : SymmetricFamily (averageOrders X) := by
  intro e f
  let d : Equiv.Perm (Equiv.Perm (Fin N)) :=
    ⟨fun p => e.trans p,fun p => e.symm.trans p,by intro p; ext; simp,by intro p; ext; simp⟩
  apply Fintype.sum_equiv (Equiv.prodCongr d (Equiv.refl J))
  intro p
  rfl

theorem deterministic_trial {X : J → Op (Fin N → A)} (hx : ∀ z, (X z).PosSemidef)
    {ε : ℝ} (ht : trial (averageOrders X) (m+1) k ε) :
    trial X (m+1) k ε := by
  obtain ⟨d,P,h⟩ := ht
  let cost (e : Equiv.Perm (Fin N)) :=
    ∑ z, ∑ w, deficit (steer (cutRows (d.trans e) (X z)) (P.effect w))
  have he (e : Equiv.Perm (Fin N)) (z : J) (w : Fin P.count) :
      deficit (steer (cutRows d (averageOrders X (e,z))) (P.effect w)) =
        permWeight N * deficit (steer (cutRows (d.trans e) (X z)) (P.effect w)) := by
    have hp : (cutRows (d.trans e) (X z)).PosSemidef := (hx z).submatrix _
    change deficit (steer (permWeight N • cutRows d (reorder (X z) e)) _) = _
    rw [cut_reorder,steer_scale,deficit_scale (steer_positive hp P w)]
  rw [Fintype.sum_prod_type] at h
  simp_rw [he,← Finset.mul_sum] at h
  by_contra hf
  have hh (e : Equiv.Perm (Fin N)) : ε < cost e :=
    lt_of_not_ge fun hle => hf ⟨d.trans e,P,hle⟩
  have hu : ∑ _ : Equiv.Perm (Fin N), permWeight N * ε <
      ∑ e, permWeight N * cost e :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => mul_lt_mul_of_pos_left (hh i) (permWeight_pos N))
  rw [← Finset.sum_mul,permWeight_sum,one_mul,← Finset.mul_sum] at hu
  exact (not_lt_of_ge h) hu

end Barrier


