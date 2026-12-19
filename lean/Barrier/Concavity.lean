import Barrier.Steering

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem State.H_trivial [Unique A] {ρ : Op A} (h : State ρ) : H ρ = 0 := by
  have he := h.entropy_dim
  simp only [Fintype.card_unique, Nat.cast_one, Real.log_one] at he
  exact le_antisymm he h.entropy_nonneg

theorem State.mi_nonneg {ρ : Op (A × B)} (h : State ρ) : 0 ≤ mi ρ := by
  let e := Equiv.prodCongr (Equiv.refl A) (Equiv.uniqueProd B Unit)
  let σ := ρ.submatrix e e
  have hs : State σ := h.relabel e
  have h1 : leftTwo σ = (dropR ρ).submatrix (Equiv.prodUnique A Unit) (Equiv.prodUnique A Unit) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rfl
  have h2 : dropL σ = (dropL ρ).submatrix (Equiv.uniqueProd B Unit) (Equiv.uniqueProd B Unit) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  have ht : H σ = H ρ := H_relabel h e
  have hc := hs.cmi_nonneg
  rw [cmi, hs.right.left.H_trivial, sub_zero, h1,h2,H_relabel h.left, H_relabel h.right, ht] at hc
  exact hc

theorem H_concave {n : ℕ} (p : Prior n) (ρ : Fin n → Op A) (h : ∀ i, State (ρ i)) :
    (∑ i, p.p i * H (ρ i)) ≤ H (∑ i, p.p i • ρ i) := by
  have hs := cq_state p h
  let e := Equiv.prodComm A (Fin n)
  have he : (cq p ρ).submatrix e e = blockDiagonal fun i => p.p i • ρ i := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [e, cq, blockDiagonal_apply, Complex.real_smul]
  have hs' := hs.relabel e
  rw [he] at hs'
  have ht := H_relabel hs e
  rw [he,H_blocks _ hs'] at ht
  have hL : dropL (cq p ρ) = ∑ i, p.p i • ρ i := by
    ext a b
    simp [dropL, cq, Matrix.sum_apply, Complex.real_smul]
  have hR : dropR (cq p ρ) = diagonal (fun i => (p.p i : ℂ)) := by
    ext i j
    have tt (k : Fin n) : ∑ a, ρ k a a = 1 := (h k).2
    by_cases hij : i = j <;> simp [dropR, cq, hij, ← Finset.mul_sum, tt]
  have hh := H_of_roots hs.left p.p (by rw [hR, charpoly_diagonal])
  have hm := hs.mi_nonneg
  rw [mi,hL,hh,← ht] at hm
  simp only [H_scale (h _).1.isHermitian, fun i => (h i).2, Complex.one_re, one_mul,
    Finset.sum_add_distrib] at hm
  linarith

theorem State.EF_le_entropy {ρ : Op (A × B)} (h : State ρ) : EF ρ ≤ H (dropR ρ) := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  have hl : dropR ρ = ∑ i, p.p i • dropR (φ i) := by
    rw [← hm]
    ext a b
    simp [dropR, Matrix.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  rw [he,hl]
  exact H_concave p _ (fun i => (hp i).1.left)

theorem Channel_trace (F : Channel A B) (X : Op A) : trace (F.act X) = trace X := by
  rw [Channel.act, trace_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => trace_mul_cycle (F.K i) X (F.K i)ᴴ)) ?_
  rw [← trace_sum, ← Matrix.sum_mul, F.tp, Matrix.one_mul]

theorem extend_marginal (F : Channel A B) (ρ : Op (E × A)) :
    dropR (extend F.act ρ) = dropR ρ := by
  ext i j
  exact Channel_trace F (block ρ i j)

theorem State.channel {ρ : Op (E × A)} (h : State ρ) (F : Channel A B) :
    State (extend F.act ρ) := by
  constructor
  · have he : extend F.act ρ = ∑ i, extend (fun X => F.K i * X * (F.K i)ᴴ) ρ := by
      ext
      simp [extend, Channel.act, Matrix.sum_apply]
    rw [he]
    apply posSemidef_sum
    intro i _
    rw [Barrier.extend_iso]
    exact h.1.mul_mul_conjTranspose_same _
  · exact (QIT.trace_ptrR (extend F.act ρ)).symm.trans
      ((congrArg trace (extend_marginal F ρ)).trans ((QIT.trace_ptrR ρ).trans h.2))

theorem extend_ensemble {n : ℕ} (p : Prior n) (φ : Fin n → Op (E × A)) (F : Channel A B) :
    extend F.act (∑ i, p.p i • φ i) = ∑ i, p.p i • extend F.act (φ i) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he : block (∑ i, p.p i • φ i) a b = ∑ i, p.p i • block (φ i) a b := by
    ext
    simp [block, Matrix.sum_apply]
  change (F.act (block _ a b)) x y = _
  rw [he, Channel.act, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, extend, of_apply, Channel.act, block, Finset.smul_sum]
  exact Finset.sum_comm

theorem State.EF_channel {ρ : Op (E × A)} (h : State ρ) (F : Channel A B) :
    EF (extend F.act ρ) ≤ EF ρ := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  rw [he, ← hm, extend_ensemble]
  apply (EF_convex p _ (fun i => (hp i).1.channel F)).trans
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  rw [← extend_marginal F (φ i)]
  exact ((hp i).1.channel F).EF_le_entropy

end Barrier
