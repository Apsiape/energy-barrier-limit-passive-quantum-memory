import Barrier.RealVelocity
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


theorem velocity_of_buffer (hh : ActiveBound b 1 h) {l : S → ℝ} (hl : Buffer h P l r)
    (hq : 0 ≤ q) :
    Velocity h (fun x => Real.exp (q*l x)) (speed b q r) := by
  refine velocity_general (fun _ => (Real.exp_pos _).le) hh fun i y hy x hx => ?_
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add,add_comm r]
  exact mul_le_mul_of_nonneg_left (hl.step i x hx y hy) hq

theorem influence_path {f : ℝ → Alg d} {u : ℝ} {l : S → ℝ}
    (hat : a ≤ t) (hf : ContinuousOn f (Set.Icc a t)) (hq : 0 ≤ q)
    (cuts : Finset ℝ) (hh : ∀ z ∈ Set.Ioo a t, z ∉ cuts →
      ∃ h : Interaction d, ActiveBound b 1 h ∧ Buffer h P l r ∧
        HasDerivAt f (Complex.I • bracket (energy h) (f z)) z)
    (hs : Supported d P (f a)) (hd : ∀ x ∈ P, d.dim x ≤ b.d₀)
    (hz : ∀ x ∈ P, l x = 0) (hu : ∀ x ∉ U, u ≤ l x) :
    ∑ x ∈ Uᶜ, influence x (f t) ≤ 2*(b.d₀:ℝ)^2 * P.card * ‖f a‖ *
      Real.exp (speed b q r*(t-a)-q*u) := by
  let w := fun x => Real.exp (q*l x)
  have hw : ∀ x, 0 ≤ w x := fun _ => (Real.exp_pos _).le
  have hi := weighted_initial hs w (fun x hx => by simp [w,hz x hx]) hd
  have hg : weighted w (f t) ≤ weighted w (f a) * Real.exp (speed b q r*(t-a)) := by
    refine weighted_growth hat hf w hw cuts fun z h₁ h₂ => ?_
    obtain ⟨k,hk,hl,he⟩ := hh z h₁ h₂
    exact ⟨k,velocity_of_buffer hk hl hq,he⟩
  have hout (x : S) (hx : x ∈ Uᶜ) : Real.exp (q*u) ≤ w x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu x (Finset.mem_compl.mp hx)) hq)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (q*u))).mp
  have ho : Real.exp (q*u) * ∑ x ∈ Uᶜ, influence x (f t) ≤ weighted w (f t) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (hout x hx)
      (influence_nn x _))).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun x _ _ => mul_nonneg (hw x) (influence_nn x _)))
  apply ho.trans
  apply (hg.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)).trans_eq
  rw [mul_left_comm,← Real.exp_add,add_sub_cancel]

theorem locality_path {f : ℝ → Alg d} {u : ℝ} {l : S → ℝ}
    (hat : a ≤ t) (hf : ContinuousOn f (Set.Icc a t)) (hq : 0 ≤ q)
    (cuts : Finset ℝ) (hh : ∀ z ∈ Set.Ioo a t, z ∉ cuts →
      ∃ h : Interaction d, ActiveBound b 1 h ∧ Buffer h P l r ∧
        HasDerivAt f (Complex.I • bracket (energy h) (f z)) z)
    (hs : Supported d P (f a)) (hd : ∀ x ∈ P, d.dim x ≤ b.d₀)
    (hz : ∀ x ∈ P, l x = 0) (hu : ∀ x ∉ U, u ≤ l x) :
    ‖f t - averageOut Uᶜ (f t)‖ ≤ 2*(b.d₀:ℝ)^2 * P.card * ‖f a‖ *
      Real.exp (speed b q r*(t-a)-q*u) :=
  (avg_dist _ _).trans (influence_path hat hf hq cuts hh hs hd hz hu)

end Barrier.LightCone

