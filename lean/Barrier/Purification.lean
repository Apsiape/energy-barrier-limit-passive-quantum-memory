import Barrier.Schmidt

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

def vectorize (V : Matrix A E ℂ) : A × E → ℂ := fun i => V i.1 i.2

def doubled (V : Matrix A E ℂ) : Op (A × E) :=
  vecMulVec (vectorize V) (star (vectorize V))

theorem doubled_live (V : Matrix A E ℂ) : dropR (doubled V) = V * Vᴴ := by
  ext
  simp [doubled, vectorize, dropR, vecMulVec_apply, Matrix.mul_apply]

theorem doubled_primed (V : Matrix A E ℂ) : dropL (doubled V) = (Vᴴ * V)ᵀ := by
  ext
  simp [doubled, vectorize, dropL, vecMulVec_apply, Matrix.mul_apply, mul_comm]

theorem State.purifier {ρ : Op A} (h : State ρ) :
    ∃ ψ : Op (A × A), Pure ψ ∧ dropR ψ = ρ := by
  obtain ⟨V,hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
  have he : dropR (doubled Vᴴ) = ρ := by
    rw [doubled_live,conjTranspose_conjTranspose]
    exact hv.symm
  have ht : trace (doubled Vᴴ) = 1 := by
    rw [← QIT.trace_ptrR (doubled Vᴴ)]
    exact (congrArg trace he).trans h.2
  exact ⟨doubled Vᴴ, ⟨⟨posSemidef_vecMulVec_self_star _,ht⟩,_,rfl⟩,he⟩

theorem State.entropy_triangle {ρ : Op (A × B)} (h : State ρ) :
    H (dropR ρ) ≤ H (dropL ρ) + H ρ := by
  obtain ⟨ψ,hp,he⟩ := h.purifier
  let e := (Equiv.prodAssoc A B (A × B)).symm
  let σ := ψ.submatrix e e
  have hs : Pure σ := hp.relabel e
  have h1 : dropR σ = dropR ρ := by
    rw [← he]
    ext a a'
    simp [σ, e, dropR, Fintype.sum_prod_type]
  have h2 : dropR (dropL σ) = dropL ρ := by
    rw [← he]
    exact (QIT.ptrL_margAB σ).symm
  have h3 : dropL (dropL σ) = dropL ψ := by
    ext i j
    simp [σ,e,dropL,Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hm := hs.1.right.mi_nonneg
  rw [mi,h2,h3,← hp.equal_entropy,he,← hs.equal_entropy,h1] at hm
  exact sub_nonneg.mp hm

theorem State.mi_upper {ρ : Op (A × B)} (h : State ρ) :
    mi ρ ≤ 2 * Real.log (Fintype.card A) := by
  have hh : H (dropL ρ) ≤ H (dropR ρ) + H ρ := by
    have h' := h.swapped.entropy_triangle
    unfold swap at h'
    rw [H_relabel h (Equiv.prodComm B A)] at h'
    exact h'
  rw [mi]
  linarith [h.left.entropy_dim]

theorem State.cmi_upper {ρ : Op (A × E × B)} (h : State ρ) :
    cmi ρ ≤ 2 * Real.log (Fintype.card A) := by
  rw [← chain]
  exact (sub_le_self _ h.pair.mi_nonneg).trans h.mi_upper

def trivialPOVM (E : Type) [Fintype E] [DecidableEq E] : POVM E :=
  ⟨1,fun _ => 1,fun _ => Matrix.PosSemidef.one,by simp⟩

theorem State.unmeasured_bound {ρ : Op (A × B × E)} (h : State ρ) :
    cmi (observe (trivialPOVM E) ρ) ≤ 2 * Real.log (Fintype.card A) :=
  (h.observed _).cmi_upper


theorem large_oneCopy {M S U : Type} [Fintype M] [Fintype S] [Fintype U]
    [DecidableEq M] [DecidableEq S] [DecidableEq U] {ψ : Op (A × M × S × U × B)}
    (h : State ψ) (hd : 1 ≤ cmi (amsu ψ)) :
    ∃ y : ℝ, IsLeast (oneCopyValues ψ) y ∧
      y ≤ 2 * EC (ends ψ) + 2 * (1 + Real.log (Fintype.card (A × M × S))) *
        cmi (amsu ψ) ^ (1/8 : ℝ) := by
  obtain ⟨y,hy⟩ := oneCopy_minimum h
  have hy' := (hy.2 (show cmi (observe (trivialPOVM B) (ends (ends ψ))) ∈ oneCopyValues ψ from
    ⟨trivialPOVM B,rfl⟩)).trans h.outer.outer.unmeasured_bound
  have := h.left.inhabited
  have := h.right.left.inhabited
  have := h.right.right.left.inhabited
  have ha : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast (Fintype.card_pos (α := A))
  have hc : (Fintype.card A : ℝ) ≤ Fintype.card (A × M × S) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast
      (Fintype.card_pos (α := M × S)))
  have hl := Real.log_le_log (by linarith : (0 : ℝ) < Fintype.card A) hc
  have hr : 1 ≤ cmi (amsu ψ) ^ (1/8 : ℝ) := Real.one_le_rpow hd (by norm_num)
  refine ⟨y,hy,hy'.trans ?_⟩
  have hp := (Real.log_nonneg ha).trans hl
  nlinarith [h.outer.EC_bounds.1]

theorem large_cost {ρ : Op (A × E × B)} (h : State ρ) (hx : 1 ≤ cmi ρ) :
    CostAt 1 ρ := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [min_eq_left (by rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hk' hz)]
  have hd := Real.log_nonneg h.smaller_ge_one
  have ht := div_nonneg h.right.left.entropy_nonneg (Nat.cast_nonneg (α := ℝ) k)
  have hb := Real.binEntropy_nonneg (by norm_num : (0 : ℝ) ≤ 1/(1+1)) (by norm_num)
  rw [omegaD]
  linarith [h.outer.cost_dim]

end Barrier
