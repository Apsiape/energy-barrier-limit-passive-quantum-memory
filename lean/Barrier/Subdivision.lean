import Barrier.PieceMaps
noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B Thermal Thermal.Visible
variable {d : Sites S} {P Q R J : Finset S} {b : Bounds} {β s c : ℝ} {h : Interaction d}
variable {K M N : Alg d} {n : ℕ}

variable {ι : Type} {F : ι → Finset S} {D : ι → Finset S}
    {Λ : ι → Alg d →L[ℂ] Alg d}

theorem averaged_union (P : Finset S) (I : Finset ι)
    (hn : ∀ i ∈ I, Supported d (F i)ᶜ N)
    (hc : J ⊆ P ∪ I.biUnion F) : Supported d Jᶜ (averageOut P N) := by
  apply support_iff_miss.mpr
  intro x hx
  have h : x ∈ J := by simpa using hx
  rcases Finset.mem_union.mp (hc h) with hx'|hx'
  · exact avg_miss hx' N
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hx'
  exact support_iff_miss.mp (avg_inside P (hn i hi)) x (by simpa using he)

theorem after_average (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (P : Finset S) (M N : Alg d) :
    weighted p (β • energy h) (M - averageOut P N) ≤
      (1+averageFactor b p P)*avoid p (β • energy h) P M +
      averageFactor b p P * weighted p (β • energy h) (M-N) := by
  apply (weighted_triangle hp _ _ (averageOut P M) _).trans
  rw [← avg_sub]
  exact add_le_add (average_deviation hp hh hs ht P M) (average_weighted hp hh hs ht P _)

theorem subdivision (hp : 1 < p) (hh : Bounded b β h)
    (hs : 1/p ≤ 1/2) (ht : 1/p ≤ s₀ b) (P : Finset S) (hn : ∀ x ∈ P, d.dim x ≤ n)
    (T : Tests d) (M : Alg d) (hc : 0 ≤ c)
    (I : Finset ι) (hJ : J ⊆ P ∪ I.biUnion F) (hF : ∀ i ∈ I, F i ⊆ D i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    (hl : ∀ i ∈ I, Removes (F i) (D i) p (1/p) (β • energy h) c (Λ i)) :
    let K := β • energy h
    let a := averageFactor b p P
    avoid p K J M ≤ (1+a)*((n : ℝ)^3 * Real.sqrt P.card * patchCost p T K P M *
      Real.exp (24 * siteCost b P * (1/p))) +
      a * ((1+c)^I.card * ∑ i ∈ I, avoid p K (D i) M) := by
  obtain ⟨N,hN,he⟩ := piece_product hp hc M I hF hd hl
  apply (avoid_le _ _ _ _ (averaged_union P I hN hJ)).trans
  apply (after_average hp hh hs ht P M N).trans
  have ha := zero_le_one.trans (averageFactor_one b hp P)
  exact add_le_add (mul_le_mul_of_nonneg_left (patch_exchange hp hh ht P hn T M) (by positivity))
    (mul_le_mul_of_nonneg_left he ha)

end Schatten
end Barrier


