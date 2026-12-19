import Barrier.BandRemoval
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

theorem scalar_power [Nonempty A] (s : ℝ) : positivePower (1 : Op A) s = 1 := by
  rw [pp_flow Matrix.PosDef.one]
  have he : QIT.mlog (1 : Op A) = 0 := CFC.log_one
  rw [he,flow,smul_zero,NormedSpace.exp_zero]

theorem average_sn (hp : 1 < p) (hs : 1/p ≤ 1/2) (P : Finset S) (X : Alg d) :
    sn p (averageOut P X) ≤ sn p X := by
  have : Nonempty (Config d) := config_ne d
  have hp' := zero_lt_one.trans hp
  have h : Close 0 (1 : Alg d) 1 := by simp [Close]
  have he := corrected_interpolation (C := (1 : Alg d)) (P := P)
    (ρ := 1) Matrix.PosDef.one hp (by positivity) hs (one_div_mul_cancel hp'.ne')
    le_rfl (by norm_num) (by simpa [avg_one] using h) (by simpa [avg_one] using h) X
  simpa [scalar_power,corrected_apply,adjoint_apply,avg_one] using he

theorem average_stationary (hp : 1 < p) (hs : 1/p ≤ 1/2)
    (hk : Supported d Pᶜ K) (X : Alg d) :
    weighted p K (averageOut P X) ≤ weighted p K X := by
  rw [weighted,← average_right (boltz_support hk _)]
  exact average_sn hp hs _ _

theorem weighted_sum (hp : 1 < p) (K X Y : Alg d) :
    weighted p K (X+Y) ≤ weighted p K X + weighted p K Y := by
  rw [weighted,Matrix.add_mul]
  exact sn_add hp _ _

theorem weighted_difference (hp : 1 < p) (K X Y : Alg d) :
    weighted p K (X-Y) ≤ weighted p K X + weighted p K Y := by
  rw [sub_eq_add_neg]
  apply (weighted_sum hp _ _ _).trans_eq
  rw [show -Y = (-1:ℝ) • Y by simp]
  simp only [weighted,Matrix.smul_mul,sn_smul hp,abs_neg,abs_one,one_mul]

theorem weighted_triangle (hp : 1 < p) (K X Y Z : Alg d) :
    weighted p K (X-Z) ≤ weighted p K (X-Y) + weighted p K (Y-Z) := by
  simpa only [sub_add_sub_cancel] using weighted_sum hp K (X-Y) (Y-Z)

theorem avoid_mono (hp : 1 < p) (K : Alg d) (h : P ⊆ Q) (M : Alg d) :
    avoid p K P M ≤ avoid p K Q M := by
  obtain ⟨Z,hz,he⟩ := avoid_min hp K Q M
  exact (avoid_le _ _ _ _ (support_mono hz (Finset.compl_subset_compl.mpr h))).trans_eq he

end Schatten
end Barrier


