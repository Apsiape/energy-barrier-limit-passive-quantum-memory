import Barrier.TensorFlags

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A tensor power of a fixed finite state admits approximate concentration
at its one-block formation entropy. Zero Schmidt probabilities are allowed. -/
theorem concentrate_copies {ρ : Op (A × B)} (h : State ρ) {δ u : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, Concentrated (copies ρ n) (Real.exp (n * (EF ρ + δ))) u := by
  obtain ⟨m,p,φ,hφ,he,ht⟩ := h.EF_minimum.1
  choose v hv using fun i => (hφ i).2
  let V := branches p.p v
  have hx (i) : columnState V i = p.p i • φ i := by
    rw [hv i]
    exact branch_scale p.nonneg v i
  have hg : V * Vᴴ = ρ := by rw [← column_sum]; simp_rw [hx,he]
  let σ (i) := dropR (φ i)
  have hs (i) : State (σ i) := (hφ i).1.left
  let w := fun i => (hs i).1.isHermitian.eigenvalues
  have hw (i) : ∑ j, w i j = 1 := Houghton.sum_eig_of_trace (hs i).1.isHermitian (hs i).2
  have hc : EF ρ = ∑ i, p.p i * ∑ a, -(w i a * Real.log (w i a)) := by
    rw [ht]
    apply Finset.sum_congr rfl
    intro i _
    rw [H,dite_eq_left (hs i).1.isHermitian]
  filter_upwards [rare_coefficients p.p w p.norm p.nonneg hw
    (fun i => (hs i).1.eigenvalues_nonneg) hc hδ hu] with n hn
  let r := Real.exp (n * (EF ρ + δ))
  choose T hT hE using fun x => word_effect hs n x (Real.exp_pos (n * (EF ρ + δ))).le
  refine ⟨_,inferInstance,inferInstance,powerFlags V n,T,?_,hT,?_⟩
  · rw [powerFlags_gram,hg]
  · apply le_trans _ hn
    refine Finset.sum_le_sum fun x _ => le_of_eq ?_
    have hd : dropR (columnState (powerFlags V n) x) =
        sampleWeight p.p x • tensorWord (fun k => σ (x k)) := by
      rw [powerFlags_left]
      simp_rw [hx, show ∀ i, dropR (p.p i • φ i) = p.p i • σ i from
        fun i => QIT.ptrR_rsmul _ _,tensorWord_scale]
      rfl
    rw [hd,Matrix.smul_mul,mass,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
      ← hE x]
    rfl

theorem Concentrated.mono {ρ : Op (A × B)} {r r' u u' : ℝ} (h : Concentrated ρ r u)
    (hr : r ≤ r') (hu : u ≤ u') : Concentrated ρ r' u' := by
  obtain ⟨I,fi,di,V,T,hv,ht,he⟩ := h
  exact ⟨I,fi,di,V,T,hv,fun i =>
    ⟨(ht i).1,(ht i).2.1,(ht i).2.2.trans hr⟩,he.trans hu⟩

end Barrier


