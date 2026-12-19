import Barrier.Polar

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

def overlap (X Y : Matrix A E ℂ) := (trace (Xᴴ * Y)).re

theorem overlap_symm (X Y : Matrix A E ℂ) : overlap X Y = overlap Y X := by
  rw [overlap, overlap, ← real_trace_adj (Xᴴ * Y), conjTranspose_mul, conjTranspose_conjTranspose]

theorem overlap_unit {X : Matrix A E ℂ} {ρ : Op A} (h : State ρ) (hx : X * Xᴴ = ρ) :
    overlap X X = 1 := by rw [overlap, trace_mul_comm, hx, h.2, Complex.one_re]

theorem overlap_add_left (X Y Z : Matrix A E ℂ) :
    overlap (X+Y) Z = overlap X Z + overlap Y Z := by
  simp [overlap, Matrix.add_mul]

theorem overlap_sub_left (X Y Z : Matrix A E ℂ) :
    overlap (X-Y) Z = overlap X Z - overlap Y Z := by
  simp [overlap, Matrix.sub_mul]

theorem overlap_sub_right (X Y Z : Matrix A E ℂ) :
    overlap X (Y-Z) = overlap X Y - overlap X Z := by
  simp [overlap, Matrix.mul_sub]

theorem overlap_nonneg (X : Matrix A E ℂ) : 0 ≤ overlap X X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem overlap_le {L R : Matrix A E ℂ} {ρ σ : Op A} (h : State ρ) (g : State σ)
    (hl : L * Lᴴ = ρ) (hr : R * Rᴴ = σ) : overlap L R ≤ fidelity ρ σ := by
  have := h.inhabited
  have factor (X : Matrix A E ℂ) (τ : Op A) (ht : State τ) (hx : X * Xᴴ = τ) :
      ∃ U : Matrix A E ℂ, ‖U‖ ≤ 1 ∧ CFC.sqrt τ * U = X := by
    have he : CFC.sqrt τ * (CFC.sqrt τ)ᴴ = X * Xᴴ := by
      rw [hx, sqrt_adj, CFC.sqrt_mul_sqrt_self _ ht.1.nonneg]
    obtain ⟨U,D,hu,he',_⟩ := gram_split he
    refine ⟨U,?_,he'⟩
    have hh : U * Uᴴ ≤ 1 :=
      (le_add_of_nonneg_right (posSemidef_self_mul_conjTranspose D).nonneg).trans_eq hu
    have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hh
      (posSemidef_self_mul_conjTranspose U).nonneg
    have hm := Matrix.l2_opNorm_conjTranspose_mul_self Uᴴ
    rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hm
    rw [hm,norm_one] at hn
    nlinarith
  obtain ⟨U,hu,heu⟩ := factor L ρ h hl
  obtain ⟨V,hv,hev⟩ := factor R σ g hr
  apply (traceNorm_dual (CFC.sqrt ρ * CFC.sqrt σ)).2
  refine ⟨V * Uᴴ,?_,?_⟩
  · apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hv
  · rw [overlap, ← heu, ← hev, conjTranspose_mul, sqrt_adj, Matrix.mul_assoc, trace_mul_comm Uᴴ]
    simp only [Matrix.mul_assoc]

def canonical (ρ : Op A) := fromCols (CFC.sqrt ρ) (0 : Op A)

theorem optimal_canonical {ρ σ : Op A} (h : State ρ) (g : State σ) :
    ∃ R : Matrix A (A ⊕ A) ℂ, canonical ρ * (canonical ρ)ᴴ = ρ ∧
      R * Rᴴ = σ ∧ overlap (canonical ρ) R = fidelity ρ σ := by
  unfold canonical
  let X := CFC.sqrt ρ * CFC.sqrt σ
  obtain ⟨U,D,ht,_,hy,_⟩ := polar_data X
  refine ⟨fromCols (CFC.sqrt σ * U) (CFC.sqrt σ * D),?_,?_,?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, sqrt_adj,
      CFC.sqrt_mul_sqrt_self _ h.1.nonneg, Matrix.zero_mul, add_zero]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_mul, conjTranspose_mul, sqrt_adj]
    calc
      _ = CFC.sqrt σ * (U * Uᴴ + D * Dᴴ) * CFC.sqrt σ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = σ := by rw [ht, Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ g.1.nonneg]
  · have he : traceNorm X = (trace (X * U)).re := by
      rw [traceNorm_root, hy, ← conjTranspose_mul, real_trace_adj, trace_mul_comm]
    rw [overlap, trace_mul_comm, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, sqrt_adj, conjTranspose_zero, Matrix.mul_zero, add_zero,
      trace_mul_cycle]
    exact he.symm

theorem optimal_overlap {ρ σ : Op A} (h : State ρ) (g : State σ) :
    ∃ L R : Matrix A (A ⊕ A) ℂ, L * Lᴴ = ρ ∧ R * Rᴴ = σ ∧ overlap L R = fidelity ρ σ :=
  ⟨canonical ρ, optimal_canonical h g⟩

theorem fidelity_bounds {ρ σ : Op A} (h : State ρ) (g : State σ) :
    0 ≤ fidelity ρ σ ∧ fidelity ρ σ ≤ 1 := by
  obtain ⟨L,R,hl,hr,he⟩ := optimal_overlap h g
  have hp := overlap_nonneg (L-R)
  rw [overlap_sub_left, overlap_sub_right, overlap_sub_right, overlap_symm R L,
    overlap_unit h hl, overlap_unit g hr, he] at hp
  exact ⟨traceNorm_pos _,by linarith⟩

theorem State.act {ρ : Op A} (h : State ρ) (F : Channel A B) : State (F.act ρ) :=
  ⟨posSemidef_sum _ (fun _ _ => h.1.mul_mul_conjTranspose_same _), (Channel_trace F ρ).trans h.2⟩

def dilate (F : Channel A B) (X : Matrix A E ℂ) : Matrix B (Fin F.count × E) ℂ :=
  Matrix.of fun b i => (F.K i.1 * X) b i.2

theorem dilate_mul (F : Channel A B) (L R : Matrix A E ℂ) :
    dilate F L * (dilate F R)ᴴ = F.act (L * Rᴴ) := by
  have hh : ∑ i, F.K i * L * (F.K i * R)ᴴ = F.act (L*Rᴴ) := by
    simp only [Channel.act, conjTranspose_mul, Matrix.mul_assoc]
  rw [← hh]
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    dilate, of_apply]

theorem fidelity_channel {ρ σ : Op A} (h : State ρ) (g : State σ) (F : Channel A B) :
    fidelity ρ σ ≤ fidelity (F.act ρ) (F.act σ) := by
  obtain ⟨L,R,hl,hr,he⟩ := optimal_overlap h g
  have hu : overlap (dilate F L) (dilate F R) = overlap L R := by
    rw [overlap, overlap, trace_mul_comm, dilate_mul, Channel_trace, trace_mul_comm]
  rw [← he, ← hu]
  apply overlap_le (h.act F) (g.act F)
  · rw [dilate_mul,hl]
  · rw [dilate_mul,hr]

theorem purified_channel {ρ σ : Op A} (h : State ρ) (g : State σ) (F : Channel A B) :
    purified (F.act ρ) (F.act σ) ≤ purified ρ σ := by
  exact Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (fidelity_bounds h g).1 (fidelity_channel h g F) 2) _)

end Barrier
