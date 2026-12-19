import Barrier.ReferenceFactor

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


/-- Exact whole-lattice comparison when the outside algebra is the reference.
No dimension or faithfulness condition is imposed on its density. -/
theorem reference_comparison (e : A × B ≃ Config d)
    {H : Op A} (hh : H.IsHermitian) {K : Alg d}
    (hk : QIT.reindexHom e K = H ⊗ₖ (1 : Op B))
    (he : ∀ Z : Alg d, Supported d Pᶜ Z →
      ∃ T : Op B, QIT.reindexHom e Z = (1 : Op A) ⊗ₖ T)
    {ρ : Alg d} (hρ : State ρ) (hm : 0 < m) :
    let p : ℝ := 2*m
    ∃ σ : Op B, State σ ∧ traceNorm (ρ.submatrix e e - gibbs 1 H ⊗ₖ σ) ≤
      2*p * avoid p K P (target p K ρ) := by
  intro p
  have := (hρ.relabel e).left.inhabited
  have hp : 1 < p := by
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold p; linarith
  obtain ⟨Z,hZ,hz,hd⟩ := initial_fit hp K P hρ
  obtain ⟨T,hT⟩ := he Z hZ
  let W := Z * boltz (1/p) K
  have hn : sn (2*m) W = 1 := hz
  have hw : QIT.reindexHom e W = boltz (1/p) H ⊗ₖ T := by
    unfold W
    rw [map_mul,hT,← boltz_map,hk]
    have hB : boltz (1/p) (H ⊗ₖ (1 : Op B)) = boltz (1/p) H ⊗ₖ (1 : Op B) :=
      boltz_map QIT.kronOne H _
    rw [hB,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hy : ((Wᴴ*W)^m).submatrix e e = exp (-H) ⊗ₖ ((Tᴴ*T)^m) := by
    change QIT.reindexHom e _ = _
    rw [map_pow,map_mul,← adj_map,hw]
    exact factor_gram hh hm T
  have hY := (gram_state hm hn).relabel e
  rw [hy] at hY
  obtain ⟨σ,hσ,ht⟩ := normalize_ref hh hY
  refine ⟨σ,hσ,?_⟩
  rw [← ht,← hy,relabel_trace]
  apply (compare_gram hm hn hρ).trans
  apply (mul_le_mul_of_nonneg_left hd (zero_lt_one.trans hp).le).trans_eq
  ring

end Schatten
end Barrier

