import Barrier.CenterPatch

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


theorem absorb_scalar (h : Interaction d) (β s : ℝ) {Y : Alg d}
    (hy : Supported d Pᶜ Y) (hY : Y.PosSemidef) (U : Finset S) :
    let G := boltz s (centered h β U)
    let T := boltz s (inside h β U)
    ∃ Z : Alg d, Supported d Pᶜ Z ∧ Z.PosSemidef ∧ G*Z*G = T*Y*T := by
  intro G T
  let W := boltz s (inside h β ∅)
  have hw := boltz_support (inside_support h β ∅) s
  have hs : Supported d Pᶜ W := support_mono hw (Finset.empty_subset _)
  have he : T = G * W := by
    have hr := boltz_out (centered_support h β U)
      (support_mono (inside_support h β ∅) (Finset.empty_subset Uᶜ)) s
    rw [show centered h β U + inside h β ∅ = inside h β U by
      rw [centered,sub_add_cancel]] at hr
    exact hr
  have hc : Commute G W :=
    commute_outside (boltz_support (centered_support h β U) s)
      (support_mono hw (Finset.empty_subset _))
  have hh : W.IsHermitian := boltz_herm (energy_herm (internal h ∅) β) s
  refine ⟨W*Y*W,support_prod (support_prod hs hy) hs,?_,?_⟩
  · simpa only [hh.eq] using hY.mul_mul_conjTranspose_same W
  rw [he]
  simp only [Matrix.mul_assoc]
  rw [hc.eq]

def regionSize (b : Bounds) (U : Finset S) :=
  (U.card:ℝ) * b.I₀ * b.J₀ + U.card * (b.d₀ : ℝ)

theorem regionSize_nonneg (b : Bounds) (U : Finset S) : 0 ≤ regionSize b U := by
  have hj := zero_le_one.trans b.hJ
  unfold regionSize
  positivity

theorem region_dim (b : Bounds) (U : Finset S) :
    (b.d₀:ℝ)^U.card ≤ Real.exp (regionSize b U) := by
  have hj := zero_le_one.trans b.hJ
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (show (b.d₀ : ℝ) ≤ Real.exp b.d₀ by linarith [Real.add_one_le_exp b.d₀]) _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp,regionSize]
  exact le_add_of_nonneg_left (by positivity)

theorem region_norm {n : ℕ} (hh : Bounded {b with d₀ := n} β h) (hs : |s| ≤ 1) (U : Finset S) :
    ‖boltz s (centered h β U)‖ ≤ Real.exp (regionSize b U) := by
  apply (herm_exp_bound ((centered_herm h β U).smul
    (show IsSelfAdjoint (-s) by simp [IsSelfAdjoint]))).trans
  rw [Real.exp_le_exp,norm_smul,Real.norm_eq_abs,abs_neg,regionSize]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans
    ((centered_norm hh U).trans (le_add_of_nonneg_right (by positivity)))

theorem center_regular {n : ℕ} (hh : Bounded {b with d₀ := n} β h)
    (hd : ∀ x ∈ U, d.dim x ≤ b.d₀) (hu : P ⊆ U) {w : ℝ} (hw : 0 ≤ w)
    (hs : |s| ≤ 1) {Y : Alg d} (hy : Supported d Pᶜ Y) (hY : Y.PosSemidef)
    {m : ℕ} (hm : 1 < (m:ℝ))
    (hρ : State ((boltz s (inside h β U) * Y * boltz s (inside h β U))^m)) :
    let G := boltz s (centered h β U)
    let T := boltz s (inside h β U)
    ∃ Z F : Alg d, Supported d Pᶜ Z ∧ IsStrictlyPositive Z ∧ Supported d Uᶜ F ∧
      F.IsHermitian ∧ IsStrictlyPositive (G*Z*G) ∧ State ((G*Z*G)^m) ∧
      traceNorm ((T*Y*T)^m - (G*Z*G)^m) ≤ 2*m*Real.exp (-w) ∧
      ‖-CFC.log (G*Z*G) - F‖ ≤ w+8*regionSize b U+1 := by
  obtain ⟨B,hb,hB,he⟩ := absorb_scalar h β s hy hY U
  rw [← he] at hρ
  intro G T
  rw [← he]
  exact regular_patch hm hu hb hB hρ
    (boltz_support (centered_support _ _ _) s) (boltz_support (centered_support _ _ _) (-s))
    (boltz_herm (centered_herm _ _ _) _) (boltz_herm (centered_herm _ _ _) _)
    (boltz_cancel _ _) (by simpa using boltz_cancel (-s) (centered h β U))
    (regionSize_nonneg _ _) hw (region_norm (b := b) (n := n) hh hs U) (region_norm (b := b) (n := n) hh (by rwa [abs_neg]) U)
    hd (region_dim _ _)

end Schatten
end Barrier

