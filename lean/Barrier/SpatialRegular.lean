import Barrier.CenterWeight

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
variable {U : Finset S}


variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

/-- Section 7 up to and including regularization. The far potential lives on the same
finite register, even if the initial state or the first exterior weight was singular. -/
theorem spatial_regular {R : Finset S} (hl : Physical μ L periodic loc h R)
    (hP : P ⊆ R)
    {w : ℝ} (hw : 0 ≤ w) {m : ℕ} (hm : 1 < (m:ℝ))
    (hs : (1 / (2 * (m:ℝ))) * adCost (uniformBounds μ) * 8 ≤ 1/2)
    {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let U := region periodic loc P w ∩ R
    let G := boltz (1/p) (centered h μ.β U)
    ∃ Z F : Alg d, Supported d Pᶜ Z ∧ IsStrictlyPositive Z ∧ Supported d Uᶜ F ∧
      F.IsHermitian ∧ IsStrictlyPositive (G*Z*G) ∧ State ((G*Z*G)^m) ∧
      traceNorm (ρ - (G*Z*G)^m) ≤
        4*p*avoid p (μ.β • energy h) P (target p (μ.β • energy h) ρ) +
          (errorScale μ P + p) * Real.exp (-decayRate μ * w) ∧
      ‖-CFC.log (G*Z*G) - F‖ ≤ w+8*regionSize (uniformBounds μ) U+1 := by
  intro p U G
  have hp : 1 ≤ p := by unfold p; linarith
  have hp' := zero_lt_one.trans_le hp
  have hs' : |1/p| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr hp'),div_le_iff₀ hp',one_mul]
    exact hp
  have hd : decayRate μ ≤ 1 := by
    rw [decayRate,div_le_iff₀ (zero_lt_one.trans_le μ.range_ge),one_mul]
    linarith [μ.range_ge,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : Real.exp (-w) ≤ Real.exp (-decayRate μ * w) := by
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact mul_le_of_le_one_left hw hd
  obtain ⟨Y,hy,hY,hb,ht⟩ := spatial_truncation hl hP hw
    (by exact_mod_cast zero_lt_one.trans hm : 0 < m) hs hρ
  obtain ⟨Z,F,hz,hZ,hf,hF,hg,hg',hr,hk⟩ := center_regular (b := uniformBounds μ) (β := μ.β)
    (n := (wide μ d).dim) hl.bounds.toBounded (U := U)
    (fun x hx => hl.dim x (Finset.mem_inter.mp hx).2) (clip_contains _ _ hP hw) hw hs' hy hY hm hb
  refine ⟨Z,F,hz,hZ,hf,hF,hg,hg',?_,hk⟩
  have hi := variation_triangle hρ hb hg'
  simp only [variation] at hi
  have hr' := hr.trans (mul_le_mul_of_nonneg_left he hp'.le)
  rw [add_mul (errorScale μ P),← add_assoc]
  exact (show _ ≤ _ + _ by linarith only [hi]).trans (add_le_add ht hr')

end Schatten
end Barrier

