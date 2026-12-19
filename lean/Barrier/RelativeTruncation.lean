import Barrier.RatioEstimate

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

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}
variable {U : Finset S} {j : ℕ}


theorem boundary_card (hh : Bounded b β h) (P : Finset S) :
    boundary h β P ≤ (P.card : ℝ) * b.I₀ * b.J₀ := by
  have he : boundary h β P = ∑ i ∈ touching h P, ‖cutTerm h β P i‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hd : Disjoint (h.supp i) P := by
      exact Finset.disjoint_left.mpr fun x hx hp =>
        hi (Finset.mem_biUnion.mpr ⟨x,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
    simp [cutTerm,hd]
  have hj : 0 ≤ b.J₀ := zero_le_one.trans b.hJ
  have hb (i : Fin h.count) : ‖cutTerm h β P i‖ ≤ b.J₀ := by
    unfold cutTerm
    split_ifs <;> first | exact (hh.2 i).2 | simpa using hj
  rw [he]
  apply (Finset.sum_le_sum (s := touching h P) fun i _ => hb i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast touching_card hh P) hj

/-- Relative truncation, with an exact depth parameter for the retained layers. -/
theorem relative_truncation (hh : Bounded b β h) (hu : P ⊆ U) (l : Layers h P U j)
    {m : ℕ} (hm : 0 < m) (hs : (1 / (2 * (m:ℝ))) * adCost b * 8 ≤ 1/2)
    {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let G := boltz (1/p) (inside h β U)
    ∃ Y : Alg d, Supported d Pᶜ Y ∧ Y.PosSemidef ∧ State ((G*Y*G)^m) ∧
      traceNorm (ρ - (G*Y*G)^m) ≤
        4*p*avoid p (β • energy h) P (target p (β • energy h) ρ) +
        64 * (1/2:ℝ)^j * boundary h β P := by
  intro p G
  have hp : 1 ≤ p := by
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold p; linarith
  obtain ⟨Y,hy,hz,hg,he⟩ := relative_state h β hu hm hρ
  refine ⟨Y,hy,hz,hg,?_⟩
  have ht := variation_le_one hρ hg
  rw [variation,div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul] at ht
  have hn := boundary_nonneg h β P
  have hr := ratio_estimate hh l (by positivity) hs
  rw [show 64 * (1/2:ℝ)^j * boundary h β P =
      4*(16 * (1/2:ℝ)^j * boundary h β P) by ring]
  apply trim_error hp (avoid_nonneg _ _ _ _) (by positivity) ht
  apply he.trans
  have hp0 : 0 ≤ 2*(m:ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hr) (by norm_num)) hp0

end Schatten
end Barrier

