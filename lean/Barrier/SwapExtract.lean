import Barrier.SwapRound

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


theorem swap_extract (hp : 1 < p) {H R T : Alg d} (h : Supported d P H)
    (g : Supported d Pᶜ R) (f : Supported d Pᶜ T) (hrt : T*R = 1)
    (hn : 0 < sn p H) (V : Alg d) :
    ∃ Z : Alg d, Supported d Pᶜ Z ∧
      sn p ((V-Z)*(H*R)) * sn p H ≤
      sn p (bracket (siteSwap d P) (V ⊗ₖ (1 : Alg d)) * ((H*R) ⊗ₖ H)) := by
  let c := (sn p H)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : sn p (c • H) = 1 := by
    rw [sn_smul hp,abs_of_pos hc]
    exact inv_mul_cancel₀ hn.ne'
  obtain ⟨Z,hz,hb⟩ := swap_round hp (support_scalar h c) he (V * (H*R))
  refine ⟨c • (Z*T),support_scalar (support_prod hz f) _,?_⟩
  have hm : (V-c • (Z*T))*(H*R) = V*(H*R) - (c • H)*Z := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc (Z*T),
      ← (commute_outside h (support_prod hz f)).eq]
    simp only [Matrix.mul_assoc,hrt,Matrix.mul_one]
  have ha : bracket (siteSwap d P) (V ⊗ₖ (1 : Alg d)) * ((H*R) ⊗ₖ H) =
      bracket (siteSwap d P) ((V*(H*R)) ⊗ₖ H) := by
    have hu := swap_split h g (T := 1) (support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _)
    rw [Matrix.mul_one] at hu
    rw [bracket,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hu.eq,← Matrix.mul_assoc
      (V ⊗ₖ (1 : Alg d)),← mul_kronecker_mul,Matrix.one_mul,bracket]
  rw [hm,ha]
  conv_rhs at hb =>
    rw [kronecker_smul,bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
      sn_smul hp,abs_of_pos hc]
  rw [mul_comm]
  exact (le_inv_mul_iff₀ hn).mp hb

end Schatten
end Barrier

