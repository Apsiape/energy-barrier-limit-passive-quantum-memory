import Barrier.MatrixMean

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

open NormedSpace
variable {K L W T : Op A}

open TwoD.B
variable {d : Sites S} {P U : Finset S}

open scoped ComplexConjugate
variable {H F J : Op A} {ε : ℝ}

variable {V R D : Op A}

open MeasureTheory
variable {f g a : ℝ → Op A}


theorem mean_fundamental (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (-Complex.I • (H*f t - f t*K - g t)) t) :
    ‖H*timeMean f - timeMean f*K - timeMean g‖ = ‖f 1 - f 0‖ := by
  let b (t : ℝ) := H*f t - f t*K
  have hb : Continuous b := (continuous_const.mul hf).sub (hf.mul continuous_const)
  have hi := ((continuous_const (y := -Complex.I)).smul (hb.sub hg) :
    Continuous (fun t => -Complex.I • (b t - g t))).intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (fun t _ => hd t) hi
  rw [intervalIntegral.integral_smul] at he
  change -Complex.I • timeMean (fun t => b t-g t) = _ at he
  rw [mean_sub hb hg,show timeMean b = H*timeMean f - timeMean f*K by
    unfold b
    rw [mean_sub (f := fun t => H*f t) (g := fun t => f t*K) (continuous_const.mul hf) (hf.mul continuous_const),
      mean_left hf,mean_right hf]] at he
  rw [← he,norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem mean_residual {M N : ℝ} (hf : Continuous f) (hg : Continuous g) (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (-Complex.I • (H*f t - f t*K - g t)) t)
    (hi : f 0 = 1)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ‖f t-1‖ ≤ ε)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖a t‖ ≤ M)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ‖g t-a t‖ ≤ N) :
    ‖H*timeMean f - timeMean f*(K+timeMean a)‖ ≤ ε + N + ε*M := by
  have hc := mean_close hf he
  have h0 := mean_fundamental hf hg hd
  rw [hi] at h0
  have h1 := mean_norm (f := fun t => g t-a t) hn
  rw [mean_sub hg ha] at h1
  rw [show H*timeMean f - timeMean f*(K+timeMean a) =
      (H*timeMean f - timeMean f*K - timeMean g) + (timeMean g-timeMean a) +
        (1-timeMean f)*timeMean a by rw [Matrix.mul_add,Matrix.sub_mul,Matrix.one_mul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h0.le.trans (he 1 ⟨zero_le_one,le_rfl⟩)) h1)) ((norm_mul_le _ _).trans ?_))
  rw [norm_sub_rev]
  exact mul_le_mul hc (mean_norm hm) (norm_nonneg _) ((norm_nonneg _).trans hc)

end Schatten
end Barrier

