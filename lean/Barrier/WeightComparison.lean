import Barrier.WeightProduct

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

open Complex.HadamardThreeLines
open scoped ComplexConjugate
open Thermal
variable [Nonempty A] {H K W T D E σ : Op A} {s C ε : ℝ}


/-- The localized weight and the original Gibbs weight give comparable
right-weighted Schatten norms for every operator. -/
theorem compare_weights (hp : 1 < p) (hk : K.IsHermitian)
    (hw : W ∈ unitary (Op A)) (hf : X = W * boltz (1/2) K * D)
    (hd : D * E = 1) (hs : s ∈ Icc (0:ℝ) (1/2))
    (hD : ‖D-1‖ ≤ ε) (hW : ‖kick K s W - 1‖ ≤ ε) (he : ε ≤ 1/2) :
    let T := X*Xᴴ
    T.PosDef ∧ ∀ M : Op A,
      sn p (M * positivePower T s) ≤ (1+6*ε)*sn p (M * boltz s K) ∧
      sn p (M * boltz s K) ≤ (1+6*ε)*sn p (M * positivePower T s) := by
  have hε := (norm_nonneg _).trans hD
  have hu : IsUnit W := IsUnit.of_mul_eq_one Wᴴ hw.2
  have hv : IsUnit D := IsUnit.of_mul_eq_one E hd
  have ht : (X * Xᴴ).PosDef := gram_strict (by rw [hf,boltz]; exact (hu.mul (Matrix.isUnit_exp _)).mul hv)
  obtain ⟨h₁,h₂⟩ := near_pair hd hD he
  obtain ⟨h₃,h₄⟩ := kick_near hw hW he
  obtain ⟨hl,hr⟩ := strip_ratios ht rfl hk hw hf hd (by linarith) h₁ h₂ hs
  refine ⟨ht,fun M => ⟨?_,?_⟩⟩
  · simpa only [forward_factor hw] using
      sn_change hp h₃ hl hε he (M * boltz s K)
  simpa only [backward_factor hw ht] using
    sn_change hp hr h₄ hε he (M * positivePower (X * Xᴴ) s)

theorem weighted_factor {U V F G : Op A}
    (hu : U ∈ unitary (Op A)) (hf : F * F⁻¹ = 1)
    (ha : boltz (1/2) K = U * X * F) :
    V * X * G = V * Uᴴ * boltz (1/2) K * (F⁻¹ * G) := by
  rw [ha]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F F⁻¹,hf,Matrix.one_mul,← Matrix.mul_assoc Uᴴ U,
    show Uᴴ * U = 1 from hu.1,Matrix.one_mul]

theorem factor_compare (hp : 1 < p) (hk : K.IsHermitian)
    {U V F G : Op A} (hu : U ∈ unitary (Op A)) (hv : V ∈ unitary (Op A))
    (hf : F * F⁻¹ = 1) (hg : G * G⁻¹ = 1) (ha : boltz (1/2) K = U * X * F)
    (hs : s ∈ Icc (0:ℝ) (1/2))
    (h : ‖F⁻¹ * G - 1‖ + ‖kick K s (V * Uᴴ) - 1‖ ≤ ε) (he : ε ≤ 1/2) :
    let Y := V * X * G
    let T := Y * Yᴴ
    T.PosDef ∧ ∀ M : Op A,
      sn p (M * positivePower T s) ≤ (1+6*ε)*sn p (M * boltz s K) ∧
      sn p (M * boltz s K) ≤ (1+6*ε)*sn p (M * positivePower T s) := by
  have hw : V * Uᴴ ∈ unitary (Op A) :=
    Submonoid.mul_mem _ hv (show Uᴴ ∈ unitary (Op A) from
      ⟨by rw [star_eq_conjTranspose,conjTranspose_conjTranspose]; exact hu.2,
        by rw [star_eq_conjTranspose,conjTranspose_conjTranspose]; exact hu.1⟩)
  have hd : F⁻¹ * G * (G⁻¹ * F) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc G,hg,Matrix.one_mul,mul_eq_one_comm.mp hf]
  exact compare_weights hp hk hw (weighted_factor hu hf ha) hd hs
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans h) he

end Schatten
end Barrier

