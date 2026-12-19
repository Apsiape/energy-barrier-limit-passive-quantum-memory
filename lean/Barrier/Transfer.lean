import Barrier.TailFlags

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem positive_pair {X Y : Op A} (hx : X.PosSemidef) (hy : 0 ≤ Y) :
    0 ≤ mass (X * Y) := by
  obtain ⟨Z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
  rw [mass,hz,Matrix.star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same Z).trace_nonneg).1

theorem loss_nonneg {T : I → Op A} (h : ∀ i, T i ≤ 1) (V : Matrix (A × B) I ℂ) :
    0 ≤ loss T V :=
  Finset.sum_nonneg fun i _ =>
    positive_pair (QIT.ptrR_posSemidef (column_positive V i)) (sub_nonneg.mpr (h i))

theorem loss_le {T : I → Op A} (h : ∀ i, 0 ≤ T i) (V : Matrix (A × B) I ℂ) :
    loss T V ≤ overlap V V := by
  rw [overlap,trace_mul_comm,← column_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn := positive_pair (QIT.ptrR_posSemidef (column_positive V i)) (h i)
  rw [Matrix.mul_sub,Matrix.mul_one,mass,trace_sub,Complex.sub_re]
  change _ - mass (QIT.ptrR (columnState V i) * T i) ≤ _
  apply (sub_le_self _ hn).trans_eq
  exact congrArg Complex.re (QIT.trace_ptrR _)

theorem loss_parallelogram (T : I → Op A) (V W : Matrix (A × B) I ℂ) :
    loss T (V+W) + loss T (V-W) = 2 * (loss T V + loss T W) := by
  unfold loss
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : columnState (V+W) i + columnState (V-W) i =
      columnState V i + columnState W i + (columnState V i + columnState W i) := by
    ext x y
    simp only [columnState,vecMulVec_apply,Pi.star_apply,Matrix.add_apply,Matrix.sub_apply,
      star_add,star_sub]
    ring
  have hm (X Y : Op (A × B)) : mass (dropR (X+Y) * (1-T i)) =
      mass (dropR X * (1-T i)) + mass (dropR Y * (1-T i)) := by
    rw [show dropR (X+Y) = dropR X + dropR Y from QIT.ptrR_add _ _,
      Matrix.add_mul,mass,trace_add,Complex.add_re]
    rfl
  rw [← hm,he,hm,hm,two_mul]

theorem loss_change {T : I → Op A} (ht : ∀ i, 0 ≤ T i) (hu : ∀ i, T i ≤ 1)
    (V W : Matrix (A × B) I ℂ) :
    loss T V ≤ 2 * (loss T W + overlap (V-W) (V-W)) := by
  have hh := loss_parallelogram T (V-W) W
  rw [sub_add_cancel] at hh
  linarith [loss_nonneg hu (V-W-W),loss_le ht (V-W)]

theorem overlap_coiso {D : Matrix I J ℂ} (hd : D * Dᴴ = 1) (X Y : Matrix A I ℂ) :
    overlap (X * D) (Y * D) = overlap X Y := by
  rw [overlap,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm Dᴴ]
  simp only [Matrix.mul_assoc,hd,Matrix.mul_one]
  rfl

theorem match_columns {ρ σ : Op A} (h : State ρ) (g : State σ)
    {V : Matrix A I ℂ} (hv : V * Vᴴ = σ) :
    ∃ W : Matrix A (I ⊕ (A ⊕ A)) ℂ, W * Wᴴ = ρ ∧
      overlap (W - fromCols V 0) (W - fromCols V 0) ≤ 2 * purified ρ σ ^ 2 := by
  obtain ⟨X,Y,hx,hy,he⟩ := optimal_overlap h g
  obtain ⟨D,hd,hd'⟩ := gram_coisometry (hy.trans hv.symm)
  refine ⟨X*D,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,hd,Matrix.mul_one,hx]
  · rw [← hd',← Matrix.sub_mul,overlap_coiso hd,overlap_sub_left,overlap_sub_right,
      overlap_sub_right,overlap_symm Y X,overlap_unit h hx,overlap_unit g hy,he,purified_sq h g]
    obtain ⟨hf,hf'⟩ := fidelity_bounds h g
    nlinarith

def Concentrated (ρ : Op (A × B)) (r u : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (V : Matrix (A × B) I ℂ) (T : I → Op A),
    V * Vᴴ = ρ ∧ (∀ i, 0 ≤ T i ∧ T i ≤ 1 ∧ mass (T i) ≤ r) ∧ loss T V ≤ u

theorem Concentrated.change {ρ σ : Op (A × B)} (h : State ρ) (g : State σ)
    {r u : ℝ} (hr : 1 ≤ r) (hc : Concentrated σ r u) :
    Concentrated ρ r (2*u + 4*purified ρ σ ^ 2) := by
  obtain ⟨I,instI,decI,V,T,hv,ht,hu⟩ := hc
  obtain ⟨W,hw,hd⟩ := match_columns h g hv
  let R : I ⊕ ((A × B) ⊕ (A × B)) → Op A := Sum.elim T (fun _ => 0)
  have hR (i) : 0 ≤ R i ∧ R i ≤ 1 ∧ mass (R i) ≤ r := by
    cases i with
    | inl i => exact ht i
    | inr j => exact ⟨le_rfl,zero_le_one,by simpa [R,mass] using zero_le_one.trans hr⟩
  refine ⟨_,inferInstance,inferInstance,W,R,hw,hR,?_⟩
  have hz : loss R (fromCols V (0 : Matrix (A × B) ((A × B) ⊕ A × B) ℂ)) = loss T V := by
    rw [loss,Fintype.sum_sum_type]
    have h0 (j : (A × B) ⊕ A × B) :
        columnState (fromCols V (0 : Matrix (A × B) ((A × B) ⊕ A × B) ℂ)) (.inr j) = 0 := by
      ext; simp [columnState,vecMulVec_apply]
    have h0' : dropR (0 : Op (A × B)) = 0 := by ext; simp [dropR]
    simp only [h0,h0',Matrix.zero_mul,mass,trace_zero,Complex.zero_re,Finset.sum_const_zero,add_zero]
    rfl
  apply (loss_change (fun i => (hR i).1) (fun i => (hR i).2.1) W (fromCols V 0)).trans
  rw [hz]
  linarith

theorem Concentrated.formation {ρ : Op (A × B)} (h : State ρ) {r u : ℝ}
    (hr : 1 ≤ r) (hc : Concentrated ρ r u) :
    EF ρ ≤ Real.log r + 2 + u * Real.log (Fintype.card A) := by
  obtain ⟨I,instI,decI,V,T,hv,ht,hu⟩ := hc
  have := h.left.inhabited
  apply (loss_formation h hv T (fun i => (ht i).1) (fun i => (ht i).2.1)
    hr (fun i => (ht i).2.2)).trans
  gcongr

end Barrier


