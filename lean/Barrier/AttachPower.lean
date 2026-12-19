import Barrier.SiteCut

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


theorem pp_relabel (e : B ≃ A) {X : Op A} (hx : X.PosSemidef) (s : ℝ) :
    positivePower (QIT.reindexHom e X) s = QIT.reindexHom e (positivePower X s) := by
  let φ := QIT.reindexHom e
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact (StarAlgHom.map_cfc φ (fun x : ℝ => x^s) X
    (Houghton.spec_continuousOn _ _) hc hx.isHermitian (hx.submatrix e).isHermitian).symm

theorem sn_relabel (e : B ≃ A) (hp : 0 < p) (X : Op A) :
    sn p (QIT.reindexHom e X) = sn p X := by
  let φ := QIT.reindexHom e
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hh := (posSemidef_conjTranspose_mul_self X).isHermitian
  have ht : φ (CFC.sqrt (Xᴴ * X)) = CFC.sqrt (φ (Xᴴ * X)) := by
    have he : 0 ≤ φ (Xᴴ * X) := (map_nonneg φ (posSemidef_conjTranspose_mul_self _).nonneg)
    rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self _).nonneg,
      CFC.sqrt_eq_real_sqrt _ he,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
    exact StarAlgHom.map_cfc φ Real.sqrt (Xᴴ * X)
      Real.continuous_sqrt.continuousOn hc hh (hh.isSelfAdjoint.map _)
  apply (Real.rpow_left_inj (nonneg _ _) (nonneg _ _) hp.ne').mp
  rw [sn_trace hp,sn_trace hp,adj_map,← map_mul,← ht,
    pp_relabel e (CFC.sqrt_nonneg _).posSemidef]
  exact congrArg Complex.re (QIT.trace_submatrix_equiv' _ e)

theorem target_relabel (e : B ≃ A) {ρ : Op A} (hρ : State ρ) (K : Op A) (p : ℝ) :
    target p (QIT.reindexHom e K) (QIT.reindexHom e ρ) =
      QIT.reindexHom e (target p K ρ) := by
  rw [target,target,pp_relabel e hρ.1,boltz_map,map_mul]

theorem test_relabel (e : B ≃ A) (hp : 0 < p) (K X M : Op A) :
    weighted p (QIT.reindexHom e K) (bracket (QIT.reindexHom e X) (QIT.reindexHom e M)) =
      weighted p K (bracket X M) := by
  rw [weighted,weighted,bracket,bracket,boltz_map,← map_mul,← map_mul,
    ← map_sub,← map_mul,sn_relabel e hp]

end Schatten
end Barrier

