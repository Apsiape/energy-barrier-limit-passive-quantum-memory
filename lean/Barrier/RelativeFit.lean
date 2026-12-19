import Barrier.GramState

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


theorem normalized_fit (hp : 1 < p) (K : Alg d) {X : Alg d} (hx : sn p X = 1)
    {Y : Alg d} (hy : Supported d Pᶜ Y) :
    ∃ Z, Supported d Pᶜ Z ∧ weighted p K Z = 1 ∧
      sn p (X-Z*boltz (1/p) K) ≤ 2*sn p (X-Y*boltz (1/p) K) := by
  let W := boltz (1/p) K
  rcases (nonneg p (Y*W)).eq_or_lt with hz|hz
  · have := config_ne d
    have ht : 0 < sn p W := boltz_sn_pos hp _ _
    have he : Y*W = 0 := zero_of_sn_zero (zero_lt_one.trans hp) hz.symm
    have hn : sn p ((sn p W)⁻¹ • W) = 1 := (sn_normalize hp hx ht).1
    refine ⟨(sn p W)⁻¹ • (1 : Alg d),support_scalar (support_iff_miss.mpr
      fun _ _ _ _ => Commute.one_left _) _,?_,?_⟩
    · rw [weighted,Matrix.smul_mul,Matrix.one_mul]; exact hn
    rw [Matrix.smul_mul,Matrix.one_mul,he,sub_zero,hx,mul_one]
    rw [show X - (sn p W)⁻¹ • W = X + (-1:ℝ) • ((sn p W)⁻¹ • W) by
      rw [neg_one_smul,sub_eq_add_neg]]
    apply (sn_add hp _ _).trans
    rw [sn_smul hp,hx,hn]; norm_num
  obtain ⟨hn,hb⟩ := sn_normalize hp hx hz
  refine ⟨(sn p (Y*W))⁻¹ • Y,support_scalar hy _,?_,?_⟩
  · rw [weighted,Matrix.smul_mul]; exact hn
  rw [Matrix.smul_mul]
  exact hb

theorem initial_fit (hp : 1 < p) (K : Alg d) (P : Finset S)
    {ρ : Alg d} (hρ : State ρ) :
    ∃ Z, Supported d Pᶜ Z ∧ weighted p K Z = 1 ∧
      sn p (positivePower ρ (1/p)-Z*boltz (1/p) K) ≤ 2*avoid p K P (target p K ρ) := by
  obtain ⟨Y,hy,he⟩ := avoid_min hp K P (target p K ρ)
  rw [← he,weighted,Matrix.sub_mul,target,Matrix.mul_assoc,
    show boltz (-(1/p)) K * boltz (1/p) K = 1 by simpa using boltz_cancel (-(1/p)) K,
    Matrix.mul_one]
  exact normalized_fit hp K (sn_root (zero_lt_one.trans hp) hρ) hy

theorem local_fit (hp : 1 < p) (K L R : Alg d) (P : Finset S)
    (hs : ∃ T, Supported d Pᶜ T ∧ boltz (1/p) K * R = T * boltz (1/p) L)
    {ρ : Alg d} (hρ : State ρ) :
    ∃ Z, Supported d Pᶜ Z ∧ weighted p L Z = 1 ∧
      sn p (positivePower ρ (1/p)-Z*boltz (1/p) L) ≤
        2*(2*avoid p K P (target p K ρ) + ‖R-1‖) := by
  obtain ⟨T,ht,he⟩ := hs
  obtain ⟨Y,hy,hn,hb⟩ := initial_fit hp K P hρ
  obtain ⟨Z,hz,hm,hc⟩ := normalized_fit hp L (sn_root (zero_lt_one.trans hp) hρ)
    (support_prod hy ht)
  refine ⟨Z,hz,hm,hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  let X := positivePower ρ (1/p)
  let W := Y * boltz (1/p) K
  have hf : X-Y*T*boltz (1/p) L = (X-W) + W*(1-R) := by
    rw [Matrix.mul_assoc Y,← he,← Matrix.mul_assoc Y,Matrix.mul_sub,Matrix.mul_one]
    change X-W*R = _
    abel
  rw [hf]
  apply (sn_add hp _ _).trans
  apply add_le_add hb
  apply (sn_mul_right hp _ _).trans
  rw [show sn p W = 1 from hn,one_mul,norm_sub_rev]

theorem support_adj {M : Alg d} (h : Supported d P M) : Supported d P Mᴴ := by
  apply support_iff_miss.mpr
  intro x hx a b
  have he := congrArg Matrix.conjTranspose (support_iff_miss.mp h x hx b a).eq
  rw [conjTranspose_mul,conjTranspose_mul,unit_adj] at he
  exact he.symm

end Schatten
end Barrier

