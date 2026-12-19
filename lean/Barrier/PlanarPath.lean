import Barrier.PlanarProfile

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


theorem projected_lower {p : S → ℕ} {H : Alg d} {C D q Q : ℝ}
    (h : Projected p H C D Q) (hq : q ≤ Q) : Projected p H C D q := by
  obtain ⟨τ,ht,k,w,A,he,ha,hb,hw⟩ := h
  refine ⟨τ,ht,k,w,A,he,ha,hb,fun i => le_trans (Finset.sum_le_sum fun j _ => ?_) (hw i)⟩
  split
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _)
  exact le_rfl

/-- The initial size enters the exponential only through the unweighted
bin bound C. The weighted bin bound D contributes a prefactor. -/
theorem segment_path (hD : μ.D = 2) (periodic : Bool) (loc : S → Point μ L)
    (z : Point μ L) {C D a b q : ℝ} {f : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q) (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ H : Alg d,
      HasDerivAt f (bracket H (f t)) t ∧ ∀ steep : Bool,
        Projected (profile periodic loc z steep) H C D (3*q+1+8*C))
    {j : ℕ} (hi : Supported d (radius periodic loc z j) (f a)) :
    ∃ (N : ℕ) (T : ℕ → Alg d),
      (∑ n ∈ Finset.range (N+1), T n = f b) ∧
      (∀ n, Supported d (radius periodic loc z (9*j+3*n)) (T n)) ∧
      ∑ n ∈ Finset.range (N+1), Real.exp (q*(3*n:ℝ)) * ‖T n‖ ≤
        2*Real.exp (32*D)*Real.exp (24*C*(j+1:ℝ))*‖f a‖ := by
  let p := joint periodic loc z
  let u := beyond p (3*j)
  let N := Finset.univ.sup u
  have hp (x : S) : u x ≤ N := Finset.le_sup (f := u) (Finset.mem_univ x)
  have hi' := supported_mono (radius_in periodic loc z j) hi
  have hq' : 1 ≤ 3*q+1 := by linarith
  have hq'' : 3*q+1+8*C*(b-a) ≤ 3*q+1+8*C :=
    add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hlen)
  have hw : layerWeight u N (3*q+1) (f b) ≤
      2*‖f a‖*Real.exp (layerCost (3*j) C D*(b-a)) := by
    refine support_path hc hd hq' hab hf cuts ?_ hi' N hp
    intro t ht hg
    obtain ⟨H,he,hH⟩ := h t ht hg
    exact ⟨H,he,projected_lower (hH false) hq'',projected_lower (hH true) hq''⟩
  refine ⟨N,fun n => layer d u n (f b),layer_exact hp _,fun n => ?_,?_⟩
  · have ht := layer_support u n (f b)
    unfold u at ht
    rw [beyond_zone] at ht
    apply supported_mono _ ht
    rw [show 9*j+3*n = 3*(3*j+n) by omega]
    exact radius_out hD periodic loc z _
  apply le_trans _ (hw.trans ?_)
  · refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_right_comm 2 ‖f a‖ _,mul_assoc 2 (Real.exp _) (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply (mul_le_of_le_one_right (by unfold layerCost; positivity) hlen).trans
  unfold layerCost
  push_cast
  linarith

end Barrier.Planar

