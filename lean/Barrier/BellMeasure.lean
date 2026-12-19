import Barrier.BellDesign
import Barrier.BellClassical
import Barrier.PassCMI
import Barrier.StripFlow
import Barrier.SmoothChannel

/-! Measuring the reference and the decoded register in conjugate bases of the weighted family.
The measured state is diagonal, and its match and product weights are computed from the
second-moment identity. -/

noncomputable section
open Matrix TwoD
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Barrier.Bell
set_option linter.unusedSectionVars false

variable {q n : ℕ}

/-- Measure the reference in basis `b`. -/
def measL (hq : 0 < q) (b : Choice q) : Channel (Fin q) (Fin q) where
  count := q
  K k := Matrix.of fun m x => if m = k then star (vec b k x) else 0
  tp := by
    ext x x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← vec_complete hq b x x']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; simp [hm]
    · simp

/-- Measure the decoded register in the conjugate basis. -/
def measR (hq : 0 < q) (b : Choice q) : Channel (Fin q) (Fin q) where
  count := q
  K k := Matrix.of fun v s => if v = k then vec b k s else 0
  tp := by
    ext s t
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← vec_complete' hq b s t]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; simp [hm]
    · simp

theorem measR_act (hq : 0 < q) (b : Choice q) (Y : Op (Fin q)) (u u' : Fin q) :
    (measR hq b).act Y u u' =
      if u = u' then ∑ s, ∑ t, vec b u s * Y s t * star (vec b u t) else 0 := by
  simp only [Channel.act, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, measR,
    Matrix.of_apply]
  rw [Finset.sum_eq_single u]
  · by_cases h : u = u'
    · subst h
      simp only [if_true, Finset.sum_mul]
      rw [Finset.sum_comm]
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem measL_lift (hq : 0 < q) (b : Choice q) {B : Type} [Fintype B] [DecidableEq B]
    (ρ : Op (Fin q × B)) (m m' : Fin q) (r r' : B) :
    liftLeft (measL hq b) ρ (m, r) (m', r') =
      if m = m' then ∑ x, ∑ x', star (vec b m x) * ρ (x, r) (x', r') * vec b m x' else 0 := by
  rw [liftLeft_apply]
  simp only [measL, Matrix.of_apply]
  rw [Finset.sum_eq_single m]
  · by_cases h : m = m'
    · subst h
      simp only [if_true, star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pass_entry (hq : 0 < q) (b : Choice q) (W : Op (Tri q n)) (x x' : Fin q)
    (z z' : Fin n) (v v' : Fin q) :
    Uniform.pass (measR hq b) W (x, z, v) (x', z', v') =
      if v = v' then ∑ s, ∑ t, vec b v s * W (x, z, s) (x', z', t) * star (vec b v t)
      else 0 := by
  change (measR hq b).act (block (Barrier.joinLeft W) (x, z) (x', z')) v v' = _
  rw [measR_act]
  rfl

def measured (hq : 0 < q) (b : Choice q) (W : Op (Tri q n)) : Op (Tri q n) :=
  liftLeft (measL hq b) (Uniform.pass (measR hq b) W)

theorem State.measured {W : Op (Tri q n)} (h : State W) (hq : 0 < q) (b : Choice q) :
    State (measured hq b W) :=
  (Uniform.pass_state (measR hq b) h).liftLeft (measL hq b)

theorem cmi_measured {W : Op (Tri q n)} (h : State W) (hq : 0 < q) (b : Choice q) :
    cmi (measured hq b W) ≤ cmi W :=
  (Uniform.left_cmi (measL hq b) (Uniform.pass_state (measR hq b) h)).trans
    (Uniform.pass_cmi (measR hq b) h)

/-- Quadratic form. -/
def quad {ι : Type} [Fintype ι] (X : Op ι) (u : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (u i) * X i j * u j

def blk (W : Op (Tri q n)) (z : Fin n) : Op (Fin q × Fin q) :=
  Matrix.of fun i j => W (i.1, z, i.2) (j.1, z, j.2)

def ket (b : Choice q) (m v : Fin q) : Fin q × Fin q → ℂ :=
  fun i => vec b m i.1 * star (vec b v i.2)

def prob (b : Choice q) (W : Op (Tri q n)) (i : Tri q n) : ℂ :=
  quad (blk W i.2.1) (ket b i.1 i.2.2)

theorem measured_diag (hq : 0 < q) (b : Choice q) {W : Op (Tri q n)}
    (hd : ∀ a a' i j u u', i ≠ j → W (a, i, u) (a', j, u') = 0) :
    measured hq b W = diagonal (prob b W) := by
  ext ⟨m, z, v⟩ ⟨m', z', v'⟩
  rw [measured, measL_lift, diagonal_apply]
  simp_rw [pass_entry]
  by_cases hm : m = m'
  · subst hm
    by_cases hv : v = v'
    · subst hv
      by_cases hz : z = z'
      · subst hz
        simp only [if_true]
        simp only [prob, quad, blk, ket, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x' _ =>
          Finset.sum_congr rfl fun t _ => ?_
        simp only [star_mul', star_star]
        ring
      · have hne : (m, z, v) ≠ (m, z', v) := fun e => hz (by simp at e; exact e)
        simp only [if_true, hne, if_false]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
        simp [hd _ _ _ _ _ _ hz]
    · have hne : (m, z, v) ≠ (m, z', v') := fun e => hv (by simp at e; exact e.2)
      simp [hv, hne]
  · have hne : (m, z, v) ≠ (m', z', v') := fun e => hm (by simp at e; exact e.1)
    simp [hm, hne]

theorem rot3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem sum_diag (g : Fin q × Fin q → ℂ) :
    ∑ i, (if i.1 = i.2 then g i else 0) = ∑ x, g (x, x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem design_quad (hq : 0 < q) (X : Op (Fin q × Fin q)) :
    ∑ b, (weight q b : ℂ) * ∑ m, quad X (ket b m m) =
      ((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ) * ((∑ x, ∑ x', X (x, x) (x', x')) + ∑ i, X i i) := by
  have h1 : ∀ b, (weight q b : ℂ) * ∑ m, quad X (ket b m m) =
      ∑ i, ∑ j, X i j * ((weight q b : ℂ) * tensorMatch b i.1 i.2 j.1 j.2) := by
    intro b
    simp only [quad, tensorMatch, Finset.mul_sum]
    rw [rot3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    simp only [ket, star_mul', star_star]
    ring
  simp_rw [h1]
  rw [rot3]
  simp_rw [← Finset.mul_sum, design hq]
  have e1 : ∀ i : Fin q × Fin q, ∑ j, X i j * (if i.1 = i.2 ∧ j.1 = j.2 then (1:ℂ) else 0) =
      if i.1 = i.2 then ∑ x', X i (x', x') else 0 := by
    intro i
    split
    · rename_i h
      simp only [h, true_and, mul_ite, mul_one, mul_zero]
      exact sum_diag (fun j => X i j)
    · rename_i h
      simp [h]
  have e2 : ∀ i : Fin q × Fin q, ∑ j, X i j * (if i.1 = j.1 ∧ i.2 = j.2 then (1:ℂ) else 0) =
      X i i := by
    intro i
    simp only [← Prod.ext_iff, mul_ite, mul_one, mul_zero]
    simp
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ)),
    ← Finset.mul_sum, e1, e2]
  rw [sum_diag (fun i => ∑ x', X i (x', x'))]

def sig (W : Op (Tri q n)) (z : Fin n) : Op (Fin q) :=
  Matrix.of fun x x' => ∑ s, W (x, z, s) (x', z, s)

def tau (W : Op (Tri q n)) (z : Fin n) : Op (Fin q) :=
  Matrix.of fun s t => ∑ x, W (x, z, s) (x, z, t)

theorem row_prob (hq : 0 < q) (b : Choice q) (W : Op (Tri q n)) (m : Fin q) (z : Fin n) :
    ∑ v, prob b W (m, z, v) = quad (sig W z) (vec b m) := by
  simp only [prob, quad, ket, blk, sig, Matrix.of_apply]
  rw [rot3]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ∀ s x' t, ∑ v, star (vec b m x * star (vec b v s)) * W (x, z, s) (x', z, t) *
      (vec b m x' * star (vec b v t)) =
      star (vec b m x) * W (x, z, s) (x', z, t) * vec b m x' *
        (if s = t then 1 else 0) := by
    intro s x' t
    rw [← vec_complete hq b s t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [star_mul', star_star]
    ring
  simp_rw [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_mul]

theorem col_prob (hq : 0 < q) (b : Choice q) (W : Op (Tri q n)) (z : Fin n) (v : Fin q) :
    ∑ m, prob b W (m, z, v) = quad (tau W z) (fun s => star (vec b v s)) := by
  simp only [prob, quad, ket, blk, tau, Matrix.of_apply]
  rw [rot3]
  simp only [Fintype.sum_prod_type]
  have hx : ∀ x s x' t, ∑ m, star (vec b m x * star (vec b v s)) * W (x, z, s) (x', z, t) *
      (vec b m x' * star (vec b v t)) =
      star (star (vec b v s)) * W (x, z, s) (x', z, t) * star (vec b v t) *
        (if x = x' then 1 else 0) := by
    intro x s x' t
    rw [← vec_complete' hq b x x', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [star_mul', star_star]
    ring
  simp_rw [hx]
  have e : ∀ x s, ∑ x', ∑ t, star (star (vec b v s)) * W (x, z, s) (x', z, t) *
      star (vec b v t) * (if x = x' then (1:ℂ) else 0) =
      ∑ t, star (star (vec b v s)) * W (x, z, s) (x, z, t) * star (vec b v t) := by
    intro x s
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [Ne.symm hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [e]
  rw [rot3]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

theorem quad_kron (σ τ : Op (Fin q)) (u w : Fin q → ℂ) :
    quad σ u * quad τ w = quad (σ ⊗ₖ τ) (fun i => u i.1 * w i.2) := by
  simp only [quad, Finset.sum_mul_sum, Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [star_mul']
  ring

theorem ket_split (b : Choice q) (m : Fin q) :
    ket b m m = fun i => vec b m i.1 * (fun s => star (vec b m s)) i.2 := rfl

theorem pair_moment (hq : 0 < q) (W : Op (Tri q n)) (z : Fin n) :
    ∑ b, (weight q b : ℂ) * ∑ m, (∑ v, prob b W (m, z, v)) * (∑ m', prob b W (m', z, m)) =
      ((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        ((∑ x, ∑ x', sig W z x x' * tau W z x x') + trace (sig W z) * trace (tau W z)) := by
  have h : ∀ b, ∑ m, (∑ v, prob b W (m, z, v)) * (∑ m', prob b W (m', z, m)) =
      ∑ m, quad (sig W z ⊗ₖ tau W z) (ket b m m) := by
    intro b
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [row_prob hq, col_prob hq, quad_kron, ket_split]
  have hk : ∑ x, ∑ x', (sig W z ⊗ₖ tau W z) (x, x) (x', x') =
      ∑ x, ∑ x', sig W z x x' * tau W z x x' := by simp [kroneckerMap_apply]
  have ht : ∑ i, (sig W z ⊗ₖ tau W z) i i = trace (sig W z) * trace (tau W z) := by
    rw [← trace_kronecker]; rfl
  simp_rw [h]
  rw [design_quad hq, hk, ht]

theorem trace_tau (W : Op (Tri q n)) (z : Fin n) : trace (tau W z) = trace (sig W z) := by
  simp only [trace, diag, tau, sig, Matrix.of_apply]
  exact Finset.sum_comm

theorem match_moment (hq : 0 < q) (W : Op (Tri q n)) (z : Fin n) :
    ∑ b, (weight q b : ℂ) * ∑ m, prob b W (m, z, m) =
      ((((q:ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        ((∑ x, ∑ x', W (x, z, x) (x', z, x')) + ∑ x, ∑ s, W (x, z, s) (x, z, s)) := by
  have h : ∀ b, ∑ m, prob b W (m, z, m) = ∑ m, quad (blk W z) (ket b m m) := fun b => rfl
  simp_rw [h]
  rw [design_quad hq]
  simp [blk, Fintype.sum_prod_type]

/-- The Bell value of a product of positive matrices is at most the product of the traces. -/
theorem psd_pair_le {σ τ : Op (Fin q)} (hs : σ.PosSemidef) (ht : τ.PosSemidef) :
    (∑ x, ∑ x', σ x x' * τ x x').re ≤ (trace σ).re * (trace τ).re := by
  have he : (∑ x, ∑ x', σ x x' * τ x x') = trace (σ * τᵀ) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]
  rw [he]
  have hn : ‖τᵀ‖ ≤ (trace τ).re := by
    rw [← Matrix.trace_transpose τ]; exact Multi.pos_op_trace ht.transpose
  have hs0 := hs.trace_nonneg
  by_cases h0 : trace σ = 0
  · rw [(hs.trace_eq_zero_iff).mp h0]; simp
  · have hr : 0 < (trace σ).re := by
      have hre := (Complex.nonneg_iff.mp hs0).1
      have him := (Complex.nonneg_iff.mp hs0).2
      rcases hre.eq_or_lt with h | h
      · exact absurd (Complex.ext (by simpa using h.symm) (by simpa using him.symm)) h0
      · exact h
    set r := (trace σ).re
    have hρ : State (((r⁻¹ : ℝ) : ℂ) • σ) := by
      refine ⟨hs.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)), ?_⟩
      rw [trace_smul, smul_eq_mul]
      have htr : trace σ = (r : ℂ) := by
        apply Complex.ext
        · simp [r]
        · simpa using (Complex.nonneg_iff.mp hs0).2.symm
      rw [htr, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
    have ht' := hρ.trace_test τᵀ
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at ht'
    have h1 : ‖trace (σ * τᵀ)‖ ≤ r * (trace τ).re := by
      have h2 := (inv_mul_le_iff₀ hr).mp (ht'.trans hn)
      exact h2
    exact (Complex.re_le_norm _).trans h1

end Barrier.Bell
