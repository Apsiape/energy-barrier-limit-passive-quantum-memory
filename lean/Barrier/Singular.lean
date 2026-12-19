import Barrier.Doubling
import Mathlib.Analysis.MeanInequalities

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


/-- Use the eigenvalues of the positive square root, with zero multiplicities retained. -/
def spectrumData (X : Op A) : A → ℝ :=
  (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian.eigenvalues

theorem sv_nonneg (X : Op A) (i : A) : 0 ≤ spectrumData X i :=
  (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.eigenvalues_nonneg i

def sn (p : ℝ) (X : Op A) := (∑ i, spectrumData X i ^ p) ^ (1/p)

theorem nonneg (p : ℝ) (X : Op A) : 0 ≤ sn p X :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sv_nonneg X i) _) _

theorem sn_pow (hp : 0 < p) (X : Op A) :
    sn p X ^ p = ∑ i, spectrumData X i ^ p := by
  have h : 0 ≤ ∑ i, spectrumData X i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sv_nonneg X i) _
  rw [sn,← Real.rpow_mul h,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem mul_contraction (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

/-- The two contractions also recover the diagonal. No invertibility is required. -/
theorem factors (X : Op A) :
    ∃ U V : Op A, ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ X = U * realDiag (spectrumData X) * V ∧
      Uᴴ * X * Vᴴ = realDiag (spectrumData X) := by
  obtain ⟨L,D,_,hx,hy,hl⟩ := polar_data X
  let Y := CFC.sqrt (Xᴴ * X)
  have hh := (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian
  let R : Op A := hh.eigenvectorUnitary
  have hv : ‖R‖ ≤ 1 := by
    cases isEmpty_or_nonempty A with
    | inl ha => rw [show R = 0 from Subsingleton.elim _ _,norm_zero]; norm_num
    | inr ha => exact (CStarRing.norm_of_mem_unitary hh.eigenvectorUnitary.property).le
  have hs : Y = R * realDiag (spectrumData X) * Rᴴ := hh.spectral_theorem
  have ht : Rᴴ * Y * R = realDiag (spectrumData X) := by
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Rᴴ * R = 1 from Unitary.coe_star_mul_self hh.eigenvectorUnitary,Matrix.one_mul,
      Matrix.mul_assoc,show Rᴴ * R = 1 from Unitary.coe_star_mul_self hh.eigenvectorUnitary,
      Matrix.mul_one]
  have hu : L * X = Y := by
    have he := congrArg Matrix.conjTranspose hy
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,sqrt_adj] at he
    exact he.symm
  refine ⟨Lᴴ * R,Rᴴ,mul_contraction (by rwa [Matrix.l2_opNorm_conjTranspose]) hv,
    by rwa [Matrix.l2_opNorm_conjTranspose],?_,?_⟩
  · calc
      X = Lᴴ * Y := hx
      _ = _ := by rw [hs]; simp only [Matrix.mul_assoc]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
      Matrix.mul_assoc _ L,hu,ht]

theorem zero_of_sn_zero (hp : 0 < p) (hz : sn p X = 0) : X = 0 := by
  have he := sn_pow hp X
  rw [hz,Real.zero_rpow hp.ne'] at he
  have hn (i : A) : spectrumData X i = 0 := by
    by_contra h
    have ht := Finset.single_le_sum (f := fun j => spectrumData X j ^ p)
      (fun j _ => Real.rpow_nonneg (sv_nonneg X j) p) (Finset.mem_univ i)
    exact (Real.rpow_pos_of_pos ((sv_nonneg X i).lt_of_ne (Ne.symm h)) p).not_ge (ht.trans_eq he.symm)
  obtain ⟨U,V,_,_,hs,_⟩ := factors X
  simpa [realDiag,hn] using hs

end Schatten
end Barrier

