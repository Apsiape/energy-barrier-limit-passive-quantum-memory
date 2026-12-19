import Barrier.KimEnvelope

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


variable {ι : Type} {C D a v : ℝ}

def price (C a v t d : ℝ) := C*t^2*Real.exp (v*|t| - a*d)

def distanceSum (X : Finset ι) (d : ι → ℝ) (r : ℝ) :=
  ∑ x ∈ X, Real.exp (-r*d x)

theorem envelope_sum (X : Finset ι) (d : ι → ℝ) (hd : ∀ x ∈ X, 0 ≤ d x)
    (hc : 0 ≤ C) (hb : 0 ≤ D) (ha : 0 ≤ a) (hv : 0 ≤ v) (t : ℝ) :
    ∃ Y : Finset ι, Y ⊆ X ∧
      (∑ x ∈ Y, price C a v t (d x)) + ((X \ Y).card:ℝ)*D ≤
        (factor C D v * distanceSum X d (decay a v)) * (Real.cosh t-1) := by
  let f (x : ι) := price C a v t (d x)
  let Y := X.filter fun x => f x ≤ D
  have hy : Y ⊆ X := Finset.filter_subset _ _
  refine ⟨Y,hy,?_⟩
  have he : (∑ x ∈ X, min (f x) D) =
      (∑ x ∈ Y, f x) + ((X \ Y).card:ℝ)*D := by
    rw [← Finset.sum_sdiff hy,add_comm (∑ _ ∈ X \ Y, _),← nsmul_eq_mul,← Finset.sum_const]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => min_eq_left (Finset.mem_filter.mp hx).2
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hx,hy'⟩ := Finset.mem_sdiff.mp hx
    exact min_eq_right (le_of_not_ge (fun e => hy' (Finset.mem_filter.mpr ⟨hx,e⟩)))
  rw [← he,distanceSum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx => envelope hc hb ha hv (hd x hx) t

/-- It suffices to estimate the evolution after moving any chosen subset of the
right endpoint into the conditioning register, paying D for each moved site. -/
theorem distance_bound [Nonempty A] [Nonempty S] [Nonempty B]
    {K : Op (A × S × B)} (h : K.IsHermitian) (hs : Split K)
    (X : Finset ι) (d : ι → ℝ) (hd : ∀ x ∈ X, 0 ≤ d x)
    (hc : 0 ≤ C) (hb : 0 ≤ D) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (ho : ∀ t : ℝ, ∀ Y ⊆ X, Ordered (flow (-K) (t*Complex.I))
      (Real.exp ((∑ x ∈ Y, price C a v t (d x)) + ((X \ Y).card:ℝ)*D))) :
    cmi (gibbs 1 K) ≤ 2*factor C D v * distanceSum X d (decay a v) := by
  rw [mul_assoc]
  apply ordered_evolution h hs (by unfold factor distanceSum; positivity)
  intro t φ hφ
  obtain ⟨Y,hy,he⟩ := envelope_sum X d hd hc hb ha hv t
  exact (ho t Y hy φ hφ).trans (Real.exp_le_exp.mpr he)

end Kim
end Barrier

