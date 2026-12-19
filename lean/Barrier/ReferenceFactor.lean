import Barrier.SpatialMarkov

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


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}

variable {m : ℕ}


theorem boltz_map (φ : Op A →⋆ₐ[ℂ] Op B) (H : Op A) (s : ℝ) :
    boltz s (φ H) = φ (boltz s H) := by
  have h := flow_map φ H ((-s:ℝ):ℂ)
  rwa [flow_real,flow_real,neg_neg] at h

theorem kron_power (X : Op A) (Y : Op B) (m : ℕ) :
    (X ⊗ₖ Y)^m = (X^m) ⊗ₖ (Y^m) := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,← mul_kronecker_mul,pow_succ,pow_succ]

theorem boltz_even (H : Op A) (hm : 0 < m) :
    (boltz (1/(2*m)) H * boltz (1/(2*m)) H)^m = exp (-H) := by
  rw [← boltz_add,boltz,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hx : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [show (m:ℝ) * -(1/(2*m)+1/(2*m)) = -1 by field_simp; ring,neg_one_smul]

theorem factor_gram {H : Op A} (hh : H.IsHermitian) (hm : 0 < m) (T : Op B) :
    let W := boltz (1/(2*m)) H ⊗ₖ T
    (Wᴴ*W)^m = exp (-H) ⊗ₖ ((Tᴴ*T)^m) := by
  intro W
  unfold W
  rw [conjTranspose_kronecker,← mul_kronecker_mul,(boltz_herm hh _).eq,kron_power,
    boltz_even _ hm]

theorem normalize_ref [Nonempty A] {H : Op A} (hh : H.IsHermitian)
    {Y : Op B} (hy : State (exp (-H) ⊗ₖ Y)) :
    ∃ σ : Op B, State σ ∧ exp (-H) ⊗ₖ Y = gibbs 1 H ⊗ₖ σ := by
  refine ⟨weight (-H) • Y,?_,?_⟩
  · have he := hy.right
    change State (QIT.ptrL _) at he
    rwa [QIT.ptrL_kronecker,mass_of_exp hh.neg,Complex.coe_smul] at he
  rw [← thermal_gibbs,thermal,smul_kronecker,kronecker_smul,smul_smul,
    inv_mul_cancel₀ (weight_pos hh.neg).ne',one_smul]

theorem relabel_trace (X Y : Op A) (e : B ≃ A) :
    traceNorm (X.submatrix e e - Y.submatrix e e) = traceNorm (X-Y) := by
  have he := variation_relabel X Y e
  unfold variation at he
  linarith

end Schatten
end Barrier

