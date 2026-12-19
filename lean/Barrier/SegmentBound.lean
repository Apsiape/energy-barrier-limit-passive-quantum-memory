import Barrier.AxisCollar

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

variable {τ : Type} [Fintype τ]
variable {M : ℕ} {root : τ → Point μ L}


def variant (H K : Alg d) : Prop := K = H ∨ K = -H ∨ K = Hᴴ ∨ K = -Hᴴ

theorem projected_variant {p : S → ℕ} {C D Q : ℝ} {H K : Alg d}
    (h : Projected p H C D Q) (hv : variant H K) :
    Projected p K C D Q := by
  rcases hv with rfl|rfl|rfl|rfl
  · exact h
  · exact projected_neg h
  · exact projected_adj h
  exact projected_neg (projected_adj h)

/-- Conjugation along planar segments. At each time the generator may
be signed or adjointed and its list may vary. The coefficient of j uses
only the unweighted per-root estimate and the geometric constants. -/
theorem segment_bound (hD : μ.D = 2) (periodic : Bool) (loc : S → Point μ L)
    (z : Point μ L) {N r M : ℕ} {C D a b q : ℝ} {f : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q) (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ H K : Alg d,
      HasDerivAt f (bracket K (f t)) t ∧ variant H K ∧
        SegmentList periodic loc N r M C D (3*q+1+8*loadBound N r M C) H)
    {j : ℕ} (hi : Supported d (radius periodic loc z j) (f a)) :
    ∃ (m : ℕ) (T : ℕ → Alg d),
      (∑ n ∈ Finset.range (m+1), T n = f b) ∧
      (∀ n, Supported d (radius periodic loc z (9*j+3*n)) (T n)) ∧
      ∑ n ∈ Finset.range (m+1), Real.exp (q*(3*n:ℝ)) * ‖T n‖ ≤
        2*Real.exp (32*loadBound N r M D)*
          Real.exp (24*loadBound N r M C*(j+1:ℝ))*‖f a‖ := by
  refine segment_path hD periodic loc z (loadBound_nonneg N r M hc)
    (loadBound_nonneg N r M hd) hq hab hlen hf cuts ?_ hi
  intro t ht ht'
  obtain ⟨H,K,hK,hv,hH⟩ := h t ht ht'
  exact ⟨K,hK,fun steep => projected_variant (hH.projection hD hc hd z steep) hv⟩

end Barrier.Planar

