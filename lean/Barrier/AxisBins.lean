import Barrier.AxisCount

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

variable {τ : Type} [Fintype τ]
variable {M : ℕ} {root : τ → Point μ L}

variable {ι : Type} [Fintype ι] {lines : Finset (Bool × Fin L)}

theorem radius_window (periodic : Bool) (loc : S → Point μ L) (z a : Point μ L)
    (steep : Bool) (r : ℕ) :
    radius periodic loc a r ⊆
      window (profile periodic loc z steep) (spanLen periodic L (diag steep a z)) (3*r) := by
  intro x hx
  have ht (i) : spanLen periodic L (offset (loc x) a i) ≤ r := by
    rw [offset,span_axis]
    exact (Finset.mem_filter.mp hx).2 i
  have he : spanLen periodic L (diag steep (loc x) z - diag steep a z) ≤ 3*r := by
    rw [diag_diff]
    exact diagonal_window _ _ _ (ht _) (ht _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,span_window he⟩

def binBudget (N M : ℕ) (C : ℝ) := (N:ℝ) * (26*M) * C

theorem axes_bin (hD : μ.D = 2) (hm : Multiplicity root M) (hl : OnAxes root lines)
    {N : ℕ} (hn : lines.card ≤ N) (periodic steep : Bool) (z : Point μ L)
    {f : τ → ι → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, ∑ j, f i j ≤ C) :
    BinBound (fun u : τ × ι => profile periodic root z steep u.1)
      (fun u => f u.1 u.2) (binBudget N M C) := by
  intro n
  rw [Fintype.sum_prod_type]
  simp only [← Finset.ite_sum_zero]
  rw [← Finset.sum_filter]
  apply (Finset.sum_le_sum fun i _ => hf i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast (axes_count hD hm hl periodic steep z n).trans
    (Nat.mul_le_mul_right (26*M) hn)

theorem axes_projected (hD : μ.D = 2) (hm : Multiplicity root M) (hl : OnAxes root lines)
    {N : ℕ} (hn : lines.card ≤ N) (steep : Bool) (z : Point μ L)
    {C D Q : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (A : τ → ι → Alg d) (w : τ → ι → ℕ)
    (hs : ∀ i j, Supported d (radius periodic loc (root i) (w i j)) (A i j))
    (h₀ : ∀ i, ∑ j, ‖A i j‖ ≤ C)
    (h₁ : ∀ i, ∑ j, Real.exp ((2*Q+1)*(3*(w i j:ℝ))) * ‖A i j‖ ≤ D) :
    Projected (profile periodic loc z steep) (∑ i, ∑ j, A i j)
      (binBudget N M C) (binBudget N M D) Q := by
  refine ⟨τ × ι,inferInstance,fun u => profile periodic root z steep u.1,
    fun u => 3*w u.1 u.2,fun u => A u.1 u.2,?_,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
  · exact fun u => supported_mono (radius_window periodic loc z (root u.1) steep _)
      (hs u.1 u.2)
  · exact axes_bin hD hm hl hn periodic steep z (f := fun i j => ‖A i j‖) hc h₀
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using axes_bin hD hm hl hn periodic steep z
    (f := fun i j => Real.exp ((2*Q+1)*(3*(w i j:ℝ))) * ‖A i j‖) hd h₁

end Barrier.Planar

