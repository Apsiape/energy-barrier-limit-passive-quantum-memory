import Barrier.RecoverOrder
/- Adapted from LaneB/SmoothedColumn of the square-tori release, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Visible
open LightCone Schatten SquareTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem orbit_cont (A B : Op ι) (X : Op ι) : Continuous (orbit A B X) := by
  have hc (K J : Op ι) : Continuous fun t => (relativeWave K J t) := by
    simp_rw [← echoZ_real]
    exact (echoZ_diff K J).continuous.comp Complex.continuous_ofReal
  exact ((hc A B).mul continuous_const).mul (hc B A)

theorem orbit_norm {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (X : Op ι) (t : ℝ) : ‖orbit A B X t‖ ≤ ‖X‖ := by
  have h1 := unitary_bound ((relative_unitary ha hb t))
  have h2 := unitary_bound ((relative_unitary hb ha t))
  unfold orbit
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) h2).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)


theorem orbit_column {A B : Alg d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {X Y : Alg d} {P : Finset S} (hx : column P X ≤ 1) {e b q R : ℝ}
    (he : 0 ≤ e) (hb' : column P (X-Y) ≤ b) (hq : 0 ≤ q)
    (hp : ∀ t, Supported d Pᶜ (relativeWave A B t))
    (hs : ∀ t : ℝ, |t| ≤ R → ∃ U ∈ unitary (Alg d), Supported d Pᶜ U ∧
      ‖relativeWave A B t - U‖ ≤ e ∧ Commute U Y) :
    column P (smearAt (1/2) (orbit A B X) - X) ≤ smearError (1/2) (2*e+2*b) 2 0 q R := by
  have hn : 0 ≤ b := le_trans (column_nonneg _ _) hb'
  have hi := smear_int (by norm_num : |(1:ℝ)/2| ≤ 1/2) (orbit_cont A B X) (orbit_norm ha hb X)
  obtain ⟨α,_,F,_,hf⟩ := column_stack (d := d) P
  rw [hf,map_sub]
  apply smear_bound (by norm_num) (by positivity) (by norm_num) hq F hi
  · intro t ht
    obtain ⟨U,hu,hp',he',hc⟩ := hs t ht
    rw [← map_sub,← hf,orbit,← relative_adj ha hb]
    apply (revolve_close (relative_unitary ha hb t) hu (hp t) hp' hx hc).trans
    gcongr
  · intro t _
    rw [zero_mul,Real.exp_zero,mul_one,orbit,← relative_adj ha hb]
    apply (norm_sub_le _ _).trans
    rw [← hf,← hf]
    have h1 := (revolve_contraction (relative_unitary ha hb t) (hp t) X).trans hx
    exact (add_le_add h1 hx).trans (by norm_num)

end Barrier.Thermal.Visible


