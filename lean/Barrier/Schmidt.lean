import Barrier.Concavity

noncomputable section
open Matrix TwoD Polynomial
open scoped Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem H_charpoly {ρ : Op A} (h : State ρ) :
    H ρ = (ρ.charpoly.roots.map (fun z : ℂ => Real.negMulLog z.re)).sum := by
  rw [H_eigen h.1.isHermitian, h.1.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem H_padded {ρ : Op A} (h : State ρ) (n : ℕ) :
    H ρ = (((Polynomial.X ^ n * ρ.charpoly).roots).map (fun z : ℂ => Real.negMulLog z.re)).sum := by
  rw [H_charpoly h, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Matrix.charpoly_monic ρ).ne_zero), Polynomial.roots_X_pow]
  simp
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

/-- The two Gram matrices have the same spectrum after adding zero eigenvalues. -/
theorem Pure.equal_entropy {ψ : Op (A × B)} (h : Pure ψ) :
    H (dropR ψ) = H (dropL ψ) := by
  obtain ⟨hs,v,rfl⟩ := h
  let V : Matrix A B ℂ := Matrix.of fun a b => v (a,b)
  have hr : dropR (vecMulVec v (star v)) = V * Vᴴ := by
    ext
    simp [V, dropR, Matrix.mul_apply, vecMulVec_apply]
  have hl : dropL (vecMulVec v (star v)) = (Vᴴ * V)ᵀ := by
    ext
    simp [V, dropL, Matrix.mul_apply, vecMulVec_apply, mul_comm]
  rw [H_padded hs.left (Fintype.card B), H_padded hs.right (Fintype.card A),
    hr, hl, charpoly_transpose, charpoly_mul_comm']

def swap (ρ : Op (A × B)) := ρ.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)

theorem State.swapped {ρ : Op (A × B)} (h : State ρ) : State (swap ρ) :=
  h.relabel (Equiv.prodComm B A)

theorem State.EF_swap_le {ρ : Op (A × B)} (h : State ρ) : EF (swap ρ) ≤ EF ρ := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  apply h.swapped.EF_minimum.2
  refine ⟨n,p,fun i => swap (φ i),fun i => (hp i).relabel (Equiv.prodComm B A),?_,?_⟩
  · rw [← hm]
    ext
    simp [swap, Matrix.sum_apply]
  · rw [he]
    exact Finset.sum_congr rfl fun i _ => congrArg (p.p i * ·) (hp i).equal_entropy

theorem State.EF_swap {ρ : Op (A × B)} (h : State ρ) : EF (swap ρ) = EF ρ :=
  le_antisymm h.EF_swap_le h.swapped.EF_swap_le

theorem State.EF_left_channel {ρ : Op (A × B)} (h : State ρ) (F : Channel A E) :
    EF (swap (extend F.act (swap ρ))) ≤ EF ρ := by
  rw [(h.swapped.channel F).EF_swap]
  exact (h.swapped.EF_channel F).trans_eq h.EF_swap

theorem State.cost_dim {ρ : Op (A × B)} (h : State ρ) : EC ρ ≤ Real.log (smaller A B) := by
  apply h.EC_bounds.2.trans
  unfold smaller
  rcases le_total (Fintype.card A) (Fintype.card B) with hle | hle
  · rw [min_eq_left hle]
    exact h.EF_le_dim
  · rw [min_eq_right hle, ← h.EF_swap]
    exact h.swapped.EF_le_dim

end Barrier
