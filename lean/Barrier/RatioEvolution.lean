import Barrier.RelativeGenerator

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


theorem ratio_ode [Nonempty A] (K D E L : Op A) (he : K-D = L-E) (hs : 0 ≤ s)
    {v : ℝ} (hv : 0 ≤ v)
    (hb : ∀ x ∈ Icc 0 s, ‖relativeGen K D E x (K-D)‖ ≤ v) :
    ‖relative K D E L s - 1‖ ≤ Real.exp (v*s) - 1 := by
  let R (x : ℝ) := relative K D E L x
  have hd (x : ℝ) : HasDerivAt (fun t => R t - 1)
      (relativeGen K D E x (K-D) * R x) x :=
    (relative_deriv K D E L he x).sub_const _
  have hc : Continuous (fun t => R t - 1) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hz : ‖R 0 - 1‖ ≤ 0 := by simp [R,relative,ratioFlow,boltz]
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := s)
    (K := v) (ε := v) hc.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) hz
    (fun x hx => by
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_right (hb x ⟨hx.1,hx.2.le⟩) (norm_nonneg _)).trans
      have ht : ‖R x‖ ≤ ‖R x-1‖ + 1 := by simpa using norm_add_le (R x-1) (1 : Op A)
      simpa [mul_add] using mul_le_mul_of_nonneg_left ht hv)
    s ⟨hs,le_rfl⟩
  apply hu.trans_eq
  by_cases h : v = 0
  · simp [h,gronwallBound_K0]
  simp [gronwallBound_of_K_ne_0 h,h]

end Schatten
end Barrier

