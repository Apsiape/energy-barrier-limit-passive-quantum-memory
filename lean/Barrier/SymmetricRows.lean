import Barrier.UniformRows

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ : Op S}
  {P : A × A → Op S} {Q : B × B → Op S} {U : I → Op S} {V : J → Op S}

variable {n : ℕ}

def permRow (A : Type) (e : Equiv.Perm (Fin n)) : Row A n ≃ Row A n :=
  ⟨fun x => x ∘ e.symm,fun x => x ∘ e,fun x => by ext; simp,fun x => by ext; simp⟩

def permBoth (A B : Type) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Registers A B n) :=
  Equiv.prodCongr (permRow A e) (permRow B e)

def shuffle (τ : Op (Registers A B n)) (e : Equiv.Perm (Fin n)) :=
  τ.submatrix (permBoth A B e) (permBoth A B e)

theorem matched_shuffle (τ : Op (Registers A B n)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    matchedPair (shuffle τ e) i = matchedPair τ (e i) := by
  ext p q
  rw [matchedPair,matchedPair,of_apply,of_apply]
  apply Fintype.sum_equiv (permBoth A B e)
  intro x
  simp [shuffle,permBoth,permRow,Function.update_comp_equiv]

theorem uniform_shuffle (hn : 1 ≤ n) (τ : Op (Registers A B n)) (h : State τ)
    {σ : Op (A × B)} (g : State σ) {b : ℝ}
    (ht : ∀ i, State (matchedPair τ i) ∧ variation (matchedPair τ i) σ ≤ b) :
    ∃ (υ : Op (Registers A B n)) (η : Op (A × B)), State υ ∧ State η ∧
      (∀ i, matchedPair υ i = η) ∧ EF υ ≤ EF τ ∧ variation η σ ≤ b := by
  have : NeZero n := ⟨by omega⟩
  let p := equiprobable (q := n) hn
  let ρ (j : Fin n) := shuffle τ (Equiv.addRight j)
  let η := average p (matchedPair τ)
  have hρ (j : Fin n) : State (ρ j) := h.relabel (permBoth A B (Equiv.addRight j))
  refine ⟨average p ρ,η,average_state p hρ,average_state p (fun i => (ht i).1),
    ?_,?_,average_bound p (fun i => (ht i).1) g (fun i => (ht i).2)⟩
  · intro i
    rw [average_pair]
    unfold η average
    apply Fintype.sum_equiv (Equiv.addLeft i)
    intro j
    simp only [p,equiprobable,ρ,matched_shuffle,Equiv.coe_addRight,Equiv.coe_addLeft]
  · apply (EF_convex p ρ hρ).trans
    calc
      _ ≤ ∑ j, p.p j * EF τ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (h.EF_relabel_le (permRow A (Equiv.addRight j))
          (permRow B (Equiv.addRight j))) (p.nonneg j)
      _ = _ := by rw [← Finset.sum_mul,p.norm,one_mul]

theorem two_lists : TwoLists := by
  refine ⟨6,by norm_num,?_⟩
  intro A S B _ _ _ _ _ _ ρ h hp n hn
  obtain ⟨t,_,hf,hc⟩ := cheap_emissions h hp
  have p := emitA_stationary h hp t
  have q := emitB_stationary h hp t
  have hm := h.right.left
  have hpair := pair_state hm p q
  have hu := pair_state hm (p.rowsA n) (q.rowsB n)
  have hclose (i : Fin n) := allPairs_close hm p q n i
  obtain ⟨υ,η,hυ,hη,hi,he,hv⟩ := uniform_shuffle hn _ hu hpair hclose
  refine ⟨υ,η,hυ,hη,hi,he.trans (pair_formation hm (p.rowsA n) (q.rowsB n)),
    le_min (variation_le_one hη h.outer) ?_⟩
  apply (variation_triangle hη hpair h.outer).trans
  have hk : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have hs := (two_outputs h hp t).trans hf
  linarith [mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg (cmi ρ))]

theorem theoremD_of_broadcast (hb : BroadcastBound) : TheoremD_statement :=
  theoremD_of_lists two_lists hb

end Barrier


