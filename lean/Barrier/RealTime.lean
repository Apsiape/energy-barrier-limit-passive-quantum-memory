import Barrier.RealGrowth
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


theorem scaled_active (hh : ActiveBound b a h) {c : ℝ} (hc : |c| ≤ 1) :
    ActiveBound b 1 (scaled h (c*a)) := by
  refine ⟨hh.1,fun i => ⟨(hh.2 i).1,?_⟩⟩
  change ‖(1:ℝ) • ((c*a) • h.term i)‖ ≤ _
  rw [one_smul,← smul_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hh.2 i).2

theorem influence_time (hh : ActiveBound b a h) {l : S → ℝ} (hl : Buffer h P l r)
    (hq : 0 ≤ q) {X : Alg d} (hs : Supported d P X) (hd : ∀ x ∈ P, d.dim x ≤ b.d₀)
    (hu : ∀ x ∉ U, j ≤ l x) (t : ℝ) :
    let Y := evolve (a • energy h) X t
    ∑ x ∈ Uᶜ, influence x Y ≤ 2*(b.d₀:ℝ)^2 * P.card * ‖X‖ *
      Real.exp (speed b q r*|t|-q*j) := by
  let c : ℝ := if 0 ≤ t then 1 else -1
  have hc : |c| ≤ 1 := by unfold c; split <;> simp
  have he : t = c * |t| := by
    dsimp [c]
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (lt_of_not_ge ‹_›)]
  let k := scaled h (c*a)
  let f := evolve (energy k) X
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  have h0 : f 0 = X := evolve_zero _ _
  have ht : evolve (a • energy h) X t = f |t| := by
    unfold f k
    rw [scaled_energy,← smul_smul,← evolve_change (a • energy h) X c,← he]
  have hb : Buffer k P l r := ⟨hl.pos,hl.nonneg,hl.zero,hl.step⟩
  have hpath := influence_path (abs_nonneg t) hf.continuousOn hq ∅
    (fun u _ _ => ⟨k,scaled_active hh hc,hb,evolve_deriv _ _ u⟩)
    (show Supported d P (f 0) by rwa [h0]) hd hl.zero hu
  simpa only [ht,h0,sub_zero] using hpath

theorem real_time (hh : ActiveBound b a h) {l : S → ℝ} (hl : Buffer h P l r)
    (hq : 0 ≤ q) {X : Alg d} (hs : Supported d P X) (hd : ∀ x ∈ P, d.dim x ≤ b.d₀)
    (hu : ∀ x ∉ U, j ≤ l x) (t : ℝ) :
    let Y := evolve (a • energy h) X t
    ‖Y - averageOut Uᶜ Y‖ ≤ 2*(b.d₀:ℝ)^2 * P.card * ‖X‖ *
      Real.exp (speed b q r*|t|-q*j) :=
  (avg_dist _ _).trans (influence_time hh hl hq hs hd hu t)

end Barrier.LightCone

