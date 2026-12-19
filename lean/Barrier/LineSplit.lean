import Barrier.LineSwap
import Barrier.PulseKernel

/-! Lemma 4.4, first part: the middle-line bound of `one_rotation` split by sites, letters and
labels, with the line integral moved inside the label integral, and the integrand identified
with the square Hilbert–Schmidt norm of the joint error at time v - y/2. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Production
open Quad
set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]

/-- One site, one letter and one label of the joint form, integrated over the rotation time. -/
def lineK (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) (x : S) (j : Labels d x)
    (X : Op (𝒜 × Config d)) (l : ℝ) : ℝ :=
  ∫ v, ∑ a, ∑ b, partition β H * kernel f β H (letter F x j) (block X a b) l v

section
variable {f : FilterData} {β : ℝ} {H : Alg d} {F : Tests d}


theorem block_integrable (hf : FormFinite f β H F) (x : S) (j : Labels d x)
    (X : Op (𝒜 × Config d)) :
    ∀ᵐ l ∂labelLaw f, ∀ a b : 𝒜, Integrable (kernel f β H (letter F x j) (block X a b) l) := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  exact (hf (block X a b) x j).1

theorem inner_integrable (hf : FormFinite f β H F) (x : S) (j : Labels d x)
    (X : Op (𝒜 × Config d)) :
    ∀ᵐ l ∂labelLaw f, Integrable (fun v => ∑ a, ∑ b,
      partition β H * kernel f β H (letter F x j) (block X a b) l v) := by
  filter_upwards [block_integrable hf x j X] with l hl
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hl a b).const_mul _

theorem lineK_ae (hf : FormFinite f β H F) (x : S) (j : Labels d x) (X : Op (𝒜 × Config d)) :
    (fun l => lineK f β H F x j X l) =ᵐ[labelLaw f]
      fun l => ∑ a, ∑ b, partition β H * ∫ v, kernel f β H (letter F x j) (block X a b) l v := by
  filter_upwards [block_integrable hf x j X] with l hl
  rw [lineK, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (hl a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hl a b).const_mul _]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

theorem lineK_integrable (hf : FormFinite f β H F) (x : S) (j : Labels d x)
    (X : Op (𝒜 × Config d)) : Integrable (fun l => lineK f β H F x j X l) (labelLaw f) := by
  refine Integrable.congr ?_ (lineK_ae hf x j X).symm
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (hf (block X a b) x j).2.const_mul _

theorem swap_ab {A' X' : Type} [Fintype A'] [Fintype X'] {J' : X' → Type}
    [∀ x, Fintype (J' x)] (T : A' → A' → (x : X') → J' x → ℝ) :
    ∑ a, ∑ b, ∑ x, ∑ j, T a b x j = ∑ x, ∑ j, ∑ a, ∑ b, T a b x j := by
  have e1 : ∀ a, (∑ b, ∑ x, ∑ j, T a b x j) = ∑ x, ∑ j, ∑ b, T a b x j := fun a => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [e1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The joint form splits by sites, letters and labels. -/
theorem form_split (hf : FormFinite f β H F) (X : Op (𝒜 × Config d)) :
    form f β H F X = ∑ x, ∑ j, ∫ l, lineK f β H F x j X l ∂labelLaw f := by
  have h1 : ∀ x j, ∫ l, lineK f β H F x j X l ∂labelLaw f =
      ∑ a, ∑ b, partition β H * ∫ l, (∫ v, kernel f β H (letter F x j) (block X a b) l v)
        ∂labelLaw f := by
    intro x j
    rw [integral_congr_ae (lineK_ae hf x j X), integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hf (block X a b) x j).2.const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hf (block X a b) x j).2.const_mul _]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  simp_rw [h1]
  calc form f β H F X = ∑ a, ∑ b, ∑ x, ∑ j, partition β H *
        ∫ l, (∫ v, kernel f β H (letter F x j) (block X a b) l v) ∂labelLaw f := by
          simp only [form, dissipation, Finset.mul_sum]
    _ = _ := swap_ab (fun a b x j => partition β H *
        ∫ l, (∫ v, kernel f β H (letter F x j) (block X a b) l v) ∂labelLaw f)

theorem lineK_pointwise_quad (x : S) (j : Labels d x) (l v : ℝ) :
    IsQuad (fun X : Op (𝒜 × Config d) =>
      ∑ a, ∑ b, partition β H * kernel f β H (letter F x j) (block X a b) l v) :=
  isQuad_sum _ _ fun a _ => isQuad_sum _ _ fun b _ =>
    ((kernel_quad f β H (letter F x j) l v).comp (blockLin a b)).const_mul _

theorem lineK_quad (hf : FormFinite f β H F) (x : S) (j : Labels d x) :
    ∀ᵐ l ∂labelLaw f, IsQuad (fun X : Op (𝒜 × Config d) => lineK f β H F x j X l) := by
  have hall : ∀ᵐ l ∂labelLaw f, ∀ p q : (𝒜 × Config d) × (𝒜 × Config d),
      Integrable (fun v => ∑ a, ∑ b, partition β H *
        kernel f β H (letter F x j) (block (unit p + unit q) a b) l v) ∧
      Integrable (fun v => ∑ a, ∑ b, partition β H *
        kernel f β H (letter F x j) (block (unit p - unit q) a b) l v) ∧
      Integrable (fun v => ∑ a, ∑ b, partition β H *
        kernel f β H (letter F x j) (block (unit p + Complex.I • unit q) a b) l v) ∧
      Integrable (fun v => ∑ a, ∑ b, partition β H *
        kernel f β H (letter F x j) (block (unit p - Complex.I • unit q) a b) l v) := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    filter_upwards [inner_integrable hf x j (unit p + unit q),
      inner_integrable hf x j (unit p - unit q),
      inner_integrable hf x j (unit p + Complex.I • unit q),
      inner_integrable hf x j (unit p - Complex.I • unit q)] with l h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hall] with l hl
  exact IsQuad.integral (Eventually.of_forall fun v => lineK_pointwise_quad x j l v) hl

theorem lineK_polar (hf : FormFinite f β H F) (x : S) (j : Labels d x) :
    PolarIntegrable (fun (X : Op (𝒜 × Config d)) l => lineK f β H F x j X l) (labelLaw f) :=
  fun _ _ => ⟨lineK_integrable hf x j _, lineK_integrable hf x j _,
    lineK_integrable hf x j _, lineK_integrable hf x j _⟩

end

/-- Lemma 4.4, first part, after one rotation: the middle-line bound with the line integral
inside the label integral, one site and letter at a time. -/
theorem line_split {b : Bath} {β : ℝ} {H₀ : Alg d} {F : Tests d} {M : SuperC (Config d)}
    {ρ : Op (𝒜 × Config d)} (hk : (β • H₀).IsHermitian) (h : regular b β H₀ F M)
    (hf : FormFinite b.filter β H₀ F) (hρ : State ρ) (hp : ρ.PosDef) :
    ∃ V : Rotations (β • H₀),
      (∀ x j, ∀ᵐ l ∂labelLaw b.filter, Integrable (fun y =>
        lineK b.filter β H₀ F x j
          (pulse (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) l *
          (1 / Real.cosh (Real.pi * y) ^ 2))) ∧
      (∀ x j, Integrable (fun l => ∫ y, lineK b.filter β H₀ F x j
          (pulse (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) l *
          (1 / Real.cosh (Real.pi * y) ^ 2)) (labelLaw b.filter)) ∧
      b.cd * ∑ x, ∑ j, ∫ l, (∫ y, lineK b.filter β H₀ F x j
          (pulse (withSystem 𝒜 (β • H₀)) (extend (rotMap V) ρ) (edgePoint y)) l *
          (1 / Real.cosh (Real.pi * y) ^ 2)) ∂labelLaw b.filter ≤
        production (β • H₀) M ρ := by
  let := config_ne d
  have : Nonempty (𝒜 × Config d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have ht := hρ.2
    simp [Matrix.trace] at ht
  obtain ⟨V, hi, hb⟩ := one_rotation hk h hf hρ hp
  refine ⟨V, ?_⟩
  set σ := extend (rotMap V) ρ
  let J := withSystem 𝒜 (β • H₀)
  have hJ : J.IsHermitian := herm_system 𝒜 hk
  let P : ℝ → Op (𝒜 × Config d) := fun y => pulse J σ (edgePoint y)
  let w : ℝ → ℝ := fun y => 1 / Real.cosh (Real.pi * y) ^ 2
  obtain ⟨b0, hb0⟩ := (strip_pulse hJ σ).bound
  have hPc : Continuous P := (strip_pulse hJ σ).holo.continuous.comp edgePoint_cont
  have hPb : ∀ y, ‖P y‖ ≤ b0 := fun y => hb0 _ (by simp [edgePoint])
  have hsw := fun x j => line_swap (lineK_quad (𝒜 := 𝒜) hf x j) (lineK_polar hf x j) hPc hPb
    line_weight_int
  refine ⟨fun x j => (hsw x j).2.1, fun x j => (hsw x j).2.2.1, ?_⟩
  have hform : ∀ y, form b.filter β H₀ F (P y) / Real.cosh (Real.pi * y) ^ 2 =
      ∑ x, ∑ j, (∫ l, lineK b.filter β H₀ F x j (P y) l ∂labelLaw b.filter) * w y := by
    intro y
    rw [form_split hf, div_eq_mul_one_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  have he : (∫ y, form b.filter β H₀ F (P y) / Real.cosh (Real.pi * y) ^ 2) =
      ∑ x, ∑ j, ∫ l, (∫ y, lineK b.filter β H₀ F x j (P y) l * w y) ∂labelLaw b.filter := by
    simp_rw [hform]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun j _ => (hsw x j).1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun j _ => (hsw x j).1]
    exact Finset.sum_congr rfl fun j _ => (hsw x j).2.2.2
  rw [← he]
  exact hb

/-- The integrand of `lineK` on the middle line is the error square over the rotation weight. -/
theorem lineK_pulse [Nonempty (Config d)] {f : FilterData} {β : ℝ} {H : Alg d} {F : Tests d}
    (hk : (β • H).IsHermitian) (x : S) (j : Labels d x) (σ : Op (𝒜 × Config d)) (y l : ℝ) :
    lineK f β H F x j (pulse (withSystem 𝒜 (β • H)) σ (edgePoint y)) l =
      ∫ v, (trace ((errW (withSystem 𝒜 (β • H)) σ (edgePoint y)
          (rotation (withSystem 𝒜 (β • H)) (v - y/2)
            (withSystem 𝒜 (adCalc (β • H) (fun x' => mult β l x' f) (letter F x j)))))ᴴ *
        errW (withSystem 𝒜 (β • H)) σ (edgePoint y)
          (rotation (withSystem 𝒜 (β • H)) (v - y/2)
            (withSystem 𝒜 (adCalc (β • H) (fun x' => mult β l x' f) (letter F x j)))))).re /
        Real.cosh (2 * Real.pi * v) := by
  rw [lineK]
  congr 1
  funext v
  rw [← joint_kernel hk f (letter F x j) σ y l v]
  have hc : Real.cosh (2 * Real.pi * v) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by field_simp

end Barrier.Production
