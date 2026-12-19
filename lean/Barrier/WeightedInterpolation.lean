import Barrier.WeightedStrip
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

open Example Thermal Thermal.Visible Complex.HadamardThreeLines
variable {K T ρ : Op A} {C s θ : ℝ} {Λ : Op A →L[ℂ] Op A}

variable [Nonempty A]

theorem interpolate_weight (hρ : ρ.PosDef) (hc : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hl : ∀ X, ‖Λ X‖ ≤ C*‖X‖)
    (hr : ∀ X, TwoD.hs (Λ X * half ρ) ≤ C*TwoD.hs (X * half ρ))
    (hp : 1 < p) (hsp : s*p = 1) (M : Op A) :
    sn p (Λ M * positivePower ρ s) ≤ C * sn p (M * positivePower ρ s) := by
  rw [pp_flow hρ]
  let K := QIT.mlog ρ
  let N := M * flow K s
  have he : action Λ K s N = Λ M * flow K s := by
    unfold action N
    rw [Matrix.mul_assoc,flow_redo,Matrix.mul_one]
  change sn p (Λ M * flow K s) ≤ C * sn p N
  rw [← he]
  obtain ⟨X,hx,hN⟩ := normalize (by linarith : 0 < p) N
  have hh := action_atom (log_herm ρ) hc hs hs' hl hr hp hsp hx
  have hh' : action Λ K s N = sn p N • action Λ K s X := by
    conv_lhs => rw [hN]
    rw [action,Matrix.smul_mul,← Complex.coe_smul,map_smul,Complex.coe_smul,Matrix.smul_mul,action]
  rw [hh',sn_smul hp,abs_of_nonneg (nonneg _ _),mul_comm C]
  exact mul_le_mul_of_nonneg_left hh (nonneg _ _)

end Schatten
end Barrier


