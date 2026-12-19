import Barrier.ExplicitTests
import Barrier.PickGenerator
import Barrier.SmallClock

/-! Proposition 4.7 of the cited production estimate (summed local tests): for each micro
and bath there is C such that, for every p ≥ 1/s₀, every allowed system, every faithful joint
input and every T > 0, some time t ∈ [0, T] and some rotation V of the closed group give
jointTests p ≤ C p² L^D T^{-2/p}. Lemmas 4.2 (`pick_time`), 4.3–4.4 (`time_tests_at`,
`freq_tests_at` with the explicit strip constant) and 4.6 (`remove_time`, `remove_freq`) are
combined; the powers combine as N^{1-2s}(CN/T)^{2s}. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ENNReal
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten

/-- A power with exponent in [0, 1] is at most max 1 x. -/
theorem rpow_le_max {x e : ℝ} (hx : 0 ≤ x) (he0 : 0 ≤ e) (he1 : e ≤ 1) : x ^ e ≤ max 1 x := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h he0).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le h he1).trans_eq (Real.rpow_one _)).trans
      (le_max_right _ _)

/-- Hölder's first factor for a family bounded by M. -/
theorem holder_count {I : Type} [Fintype I] (g : I → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ i, g i ≤ M) {q : ℝ} (hq1 : q < 1) :
    (∑ i, ENNReal.ofReal (g i) ^ (1 / (1 - q))) ^ (1 - q) ≤
      ENNReal.ofReal ((Fintype.card I : ℝ) ^ (1 - q) * M) := by
  have h1 : 0 < 1 - q := by linarith
  calc (∑ i, ENNReal.ofReal (g i) ^ (1 / (1 - q))) ^ (1 - q)
      ≤ (∑ _i : I, ENNReal.ofReal M ^ (1 / (1 - q))) ^ (1 - q) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (hgM i)) (by positivity)) h1.le
    _ = ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal M ^ (1 / (1 - q))) ^ (1 - q) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card I : ℝ≥0∞) ^ (1 - q) * ENNReal.ofReal M := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel h1.ne', ENNReal.rpow_one]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) h1.le, ENNReal.ofReal_natCast]

/-- The numerical combination N^{1-2s}(AN/T)^{2s} ≤ max 1 A · N · T^{-2s}. -/
theorem num_bound {Nc M s Crem Q A N T K : ℝ} (hNc : 0 ≤ Nc) (hM : 0 ≤ M) (hs0 : 0 < s)
    (hs : s < 1/2) (hCrem : 0 ≤ Crem) (hQ0 : 0 ≤ Q) (hA : 0 ≤ A) (hN : 0 < N) (hT : 0 < T)
    (hQ : Q ≤ A * N / T) (hK : 0 ≤ K) (hcard : Nc ≤ K * N) {X : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (Nc ^ (1 - 2*s) * M)) :
    ENNReal.ofReal Crem * (X * ENNReal.ofReal Q ^ (2*s)) ≤
      ENNReal.ofReal (Crem * M * max 1 K * max 1 A * N * T ^ (-(2*s))) := by
  have h1 : 0 ≤ 1 - 2*s := by linarith
  have h2 : 0 ≤ 2*s := by linarith
  calc ENNReal.ofReal Crem * (X * ENNReal.ofReal Q ^ (2*s))
      ≤ ENNReal.ofReal Crem * (ENNReal.ofReal (Nc ^ (1 - 2*s) * M) *
          ENNReal.ofReal ((A * N / T) ^ (2*s))) := by
        gcongr
        rw [ENNReal.ofReal_rpow_of_nonneg hQ0 h2]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hQ0 hQ h2)
    _ = ENNReal.ofReal (Crem * (Nc ^ (1 - 2*s) * M * (A * N / T) ^ (2*s))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCrem]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hNc' : Nc ^ (1 - 2*s) ≤ max 1 K * N ^ (1 - 2*s) := by
          calc Nc ^ (1 - 2*s) ≤ (K * N) ^ (1 - 2*s) := Real.rpow_le_rpow hNc hcard h1
            _ = K ^ (1 - 2*s) * N ^ (1 - 2*s) := Real.mul_rpow hK hN.le
            _ ≤ max 1 K * N ^ (1 - 2*s) := by
                gcongr
                exact rpow_le_max hK h1 (by linarith)
        have hAN : (A * N / T) ^ (2*s) ≤ max 1 A * N ^ (2*s) * T ^ (-(2*s)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hA hN.le, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]
          gcongr
          exact rpow_le_max hA h2 (by linarith)
        have hNN : N ^ (1 - 2*s) * N ^ (2*s) = N := by
          rw [← Real.rpow_add hN, sub_add_cancel, Real.rpow_one]
        calc Crem * (Nc ^ (1 - 2*s) * M * (A * N / T) ^ (2*s))
            ≤ Crem * (max 1 K * N ^ (1 - 2*s) * M * (max 1 A * N ^ (2*s) * T ^ (-(2*s)))) := by
              gcongr
          _ = Crem * M * max 1 K * max 1 A * (N ^ (1 - 2*s) * N ^ (2*s)) * T ^ (-(2*s)) := by
              ring
          _ = _ := by rw [hNN]

/-- The number of letters is at most occupancy · dim² · L^D. -/
theorem letters_card {μ : Micro} {L : ℕ} {periodic : Bool} {Vtx : Type} [Fintype Vtx]
    [DecidableEq Vtx] {loc : Vtx → Point μ L} {d : Sites Vtx} {h : Interaction d}
    (hl : LocalBounds μ L periodic loc h) :
    (Fintype.card (Σ x : Vtx, Labels d x) : ℝ) ≤
      ((μ.occupancy : ℝ) * (μ.dim : ℝ) ^ 2) * (L : ℝ) ^ μ.D := by
  rw [Fintype.card_sigma]
  push_cast
  calc ∑ x : Vtx, (Fintype.card (Labels d x) : ℝ) ≤ ∑ _x : Vtx, (μ.dim : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Labels, Fintype.card_fin, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hl.2.1 x).1) 2
    _ = (Fintype.card Vtx : ℝ) * (μ.dim : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((μ.occupancy : ℝ) * (L : ℝ) ^ μ.D) * (μ.dim : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (sites_le hl) (by positivity)
    _ = _ := by ring

theorem s0_pos (bd : Bounds) : 0 < s₀ bd := by
  have := bd.hJ
  have h1 : (1 : ℝ) ≤ bd.m₀ := by exact_mod_cast bd.hm
  have h2 : (1 : ℝ) ≤ bd.I₀ := by exact_mod_cast bd.hI
  unfold s₀
  positivity

theorem withSystem_kron {S : Type} [Fintype S] [DecidableEq S] (𝒜 : Type) [Fintype 𝒜]
    [DecidableEq 𝒜] (X : Op S) : withSystem 𝒜 X = (1 : Op 𝒜) ⊗ₖ X := rfl

/-- The joint tests are the summed unfiltered errors at s = 1/p. -/
theorem jointTests_letters {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Nonempty (𝒜 × Config d)]
    {σ : Op (𝒜 × Config d)} (hσ : σ.PosDef) {p : ℝ} (hp : 0 < p) (F : Tests d) (K : Alg d) :
    Ancilla.jointTests p F K σ = ∑ x, ∑ k, sn (1 / (1 / p)) (errW (withSystem 𝒜 K) σ
      ((1 / p : ℝ) : ℂ) (withSystem 𝒜 (letter F x k))) ^ 2 := by
  rw [jointTests_errW hσ p F K, one_div_one_div]
  rfl

theorem stripK_pos : 0 < stripK := by
  unfold stripK
  have : 0 ≤ stripG := Real.sqrt_nonneg _
  positivity

/-- The explicit constant of Lemma 4.4 is at most 2·stripK·p². -/
theorem strip_poly {p : ℝ} (hp0 : 0 < p) (hs4 : 1 / p ≤ 1/4) :
    stripC (1 / p) * 2 ^ (1 - 2 * (1 / p)) ≤ 2 * stripK * p ^ 2 := by
  have hs0 : 0 < 1 / p := by positivity
  have h1 := stripC_le hs0 hs4
  have h2 : (2 : ℝ) ^ (1 - 2 * (1 / p)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
  have h3 : stripK / (1 / p) ^ 2 = stripK * p ^ 2 := by field_simp
  rw [h3] at h1
  calc stripC (1 / p) * 2 ^ (1 - 2 * (1 / p)) ≤ stripK * p ^ 2 * 2 :=
        mul_le_mul h1 h2 (by positivity) (by have := stripK_pos; positivity)
    _ = _ := by ring

/-- Proposition 4.7 for the time row. -/
theorem summed_time (μ : Micro) (b : Bath) {bt : ℝ} (hbt : 0 < bt)
    (hfilt : b.filter = .time bt hbt) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 1 / s₀ (uniformBounds μ) ≤ p →
      ∀ (L : ℕ) (Vtx : Type) [Fintype Vtx] [DecidableEq Vtx] (periodic : Bool)
        (loc : Vtx → Point μ L) (d : Sites Vtx) (h : Interaction d),
      LocalBounds μ L periodic loc h → 1 ≤ L →
      ∀ (F : Tests d) (M : ℝ → SuperC (Config d)) (R : Propagator (Config d)),
      Dynamics b μ.β (energy h) F M R → ∀ T : ℝ, 0 < T →
      ∀ ρ : Op (Config d × Config d), State ρ → ρ.PosDef →
      ∃ t ∈ Icc (0:ℝ) T, ∃ V : Rotations (μ.β • energy h),
        Ancilla.jointTests p F (μ.β • energy h) (extend (rotMap V) (extend (R t 0) ρ)) ≤
          C₁ * p ^ 2 * (L : ℝ) ^ μ.D * T ^ (-(2 / p)) := by
  set bd := uniformBounds μ
  obtain ⟨Crem, hCrem, hrem⟩ := remove_time bd μ.temp hbt
  set a₀ := Real.exp (1 / (64 * bt)) * (μ.dim : ℝ) ^ 2 with ha₀
  set c := b.cd * Real.exp (-(2 * Real.pi)) with hcdef
  have hc : 0 < c := mul_pos b.pos (Real.exp_pos _)
  set K := (μ.occupancy : ℝ) * (μ.dim : ℝ) ^ 2 with hKdef
  set A := allowance μ / c with hAdef
  have hA : 0 ≤ A := div_nonneg (allowance_pos μ).le hc.le
  have hK0 : 0 ≤ K := by positivity
  have hSK := stripK_pos
  have hm1 : (1 : ℝ) ≤ max 1 a₀ := le_max_left _ _
  refine ⟨Crem * (2 * stripK * max 1 a₀ ^ 2) * max 1 K * max 1 A, by positivity, ?_⟩
  intro p hp L Vtx _ _ periodic loc d h hl hL F M R hd T hT ρ hρ hpd
  have hs0' := s0_pos bd
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hs : 1 / p ≤ s₀ bd := (one_div_le hp0 hs0').mpr hp
  have hs0 : 0 < 1 / p := by positivity
  have hs4 : 1 / p ≤ 1/4 := hs.trans (s0_le bd)
  have hs2 : 1 / p < 1/2 := by linarith
  haveI := config_ne d
  obtain ⟨t, ht, hreg, hst, hpdt, hprod⟩ := pick_time hl hd hT hρ hpd
  obtain ⟨V, hV⟩ := time_tests_at hs0 hs2 (stripC_pos _) (strip_explicit hs0 hs2) Vtx d
    (Config d) b bt hbt hfilt μ.β (energy h) F (M t) (path R ρ t) (energy_herm h μ.β) hreg
    hd.finite hst hpdt
  refine ⟨t, Ioo_subset_Icc_self ht, V, ?_⟩
  obtain ⟨W, hw, _, he⟩ := extend_rot (A := Config d) (energy_herm h μ.β) V
  have hσ : (extend (rotMap V) (path R ρ t)).PosDef := by
    rw [he]
    exact QIT.posDef_unitary_conj ⟨W, hw⟩ hpdt
  have hR := hrem Vtx d h (Config d) F (extend (rotMap V) (path R ρ t)) (1 / p) hl.toBounded
    hs0 hs
  have hJT := jointTests_letters (𝒜 := Config d) hσ hp0 F (μ.β • energy h)
  have hN : 0 < (L : ℝ) ^ μ.D := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hP0 := (cost_budget (A := Config d) (energy_herm h μ.β) hreg hst hpdt).1
  set C' := stripC (1 / p) * 2 ^ (1 - 2 * (1 / p)) with hC'def
  have hC'0 : 0 ≤ C' := by have := stripC_pos (1 / p); positivity
  set M₀ := C' * max 1 a₀ ^ 2 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hg : ∀ q : (Σ x : Vtx, Labels d x),
      C' * (Real.exp (1 / (64 * bt)) * ‖letter F q.1 q.2‖) ^ (2 - 4 * (1 / p)) ≤ M₀ := by
    intro q
    have hw0 : 0 ≤ Real.exp (1 / (64 * bt)) * ‖letter F q.1 q.2‖ := by positivity
    have hwa : Real.exp (1 / (64 * bt)) * ‖letter F q.1 q.2‖ ≤ max 1 a₀ := by
      refine le_trans ?_ (le_max_right _ _)
      refine mul_le_mul_of_nonneg_left ((letter_bound F q.1 q.2).trans ?_) (Real.exp_pos _).le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hl.2.1 q.1).1) 2
    have h1 : (Real.exp (1 / (64 * bt)) * ‖letter F q.1 q.2‖) ^ (2 - 4 * (1 / p)) ≤
        max 1 a₀ ^ (2 - 4 * (1 / p)) := Real.rpow_le_rpow hw0 hwa (by linarith)
    have h2 : max 1 a₀ ^ (2 - 4 * (1 / p)) ≤ max 1 a₀ ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hC'0
  have hX := holder_count (fun q : (Σ x : Vtx, Labels d x) =>
    C' * (Real.exp (1 / (64 * bt)) * ‖letter F q.1 q.2‖) ^ (2 - 4 * (1 / p))) hM₀0 hg
    (q := 2 * (1 / p)) (by linarith)
  rw [Fintype.sum_sigma] at hX
  have hQ : production (μ.β • energy h) (M t) (path R ρ t) / c ≤ A * (L : ℝ) ^ μ.D / T := by
    rw [hAdef, div_le_iff₀ hc]
    calc production (μ.β • energy h) (M t) (path R ρ t) ≤ allowance μ * (L : ℝ) ^ μ.D / T :=
          hprod
      _ = allowance μ / c * (L : ℝ) ^ μ.D / T * c := by field_simp
  have hnum := num_bound (Nc := (Fintype.card (Σ x : Vtx, Labels d x) : ℝ)) (Nat.cast_nonneg _)
    hM₀0 hs0 hs2 hCrem.le (div_nonneg hP0 hc.le) hA hN hT hQ hK0 (letters_card hl) hX
  have hfin : Crem * M₀ * max 1 K * max 1 A * (L : ℝ) ^ μ.D * T ^ (-(2 * (1 / p))) ≤
      Crem * (2 * stripK * max 1 a₀ ^ 2) * max 1 K * max 1 A * p ^ 2 * (L : ℝ) ^ μ.D *
        T ^ (-(2 / p)) := by
    have e : -(2 * (1 / p)) = -(2 / p) := by ring
    rw [e]
    have hM : M₀ ≤ 2 * stripK * max 1 a₀ ^ 2 * p ^ 2 := by
      calc M₀ = C' * max 1 a₀ ^ 2 := rfl
        _ ≤ 2 * stripK * p ^ 2 * max 1 a₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (strip_poly hp0 hs4) (by positivity)
        _ = _ := by ring
    have hT0 : 0 ≤ T ^ (-(2 / p)) := Real.rpow_nonneg hT.le _
    calc Crem * M₀ * max 1 K * max 1 A * (L : ℝ) ^ μ.D * T ^ (-(2 / p))
        ≤ Crem * (2 * stripK * max 1 a₀ ^ 2 * p ^ 2) * max 1 K * max 1 A * (L : ℝ) ^ μ.D *
            T ^ (-(2 / p)) := by gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  change ENNReal.ofReal (Ancilla.jointTests p F (μ.β • energy h)
    (extend (rotMap V) (path R ρ t))) ≤ _
  rw [hJT]
  calc _ ≤ _ := hR
    _ ≤ ENNReal.ofReal Crem * ((∑ x, ∑ j, ENNReal.ofReal (C' *
          (Real.exp (1 / (64 * bt)) * ‖letter F x j‖) ^ (2 - 4 * (1 / p))) ^
            (1 / (1 - 2 * (1 / p)))) ^ (1 - 2 * (1 / p)) *
          ENNReal.ofReal (production (μ.β • energy h) (M t) (path R ρ t) / c) ^ (2 * (1 / p))) := by
        refine mul_le_mul_of_nonneg_left (hV.trans (le_of_eq ?_)) zero_le
        rw [ENNReal.ofReal_div_of_pos hc]
    _ ≤ _ := hnum
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

theorem strip_poly2 {p : ℝ} (hp0 : 0 < p) (hs4 : 1 / p ≤ 1/4) :
    stripC (1 / p) * (2 ^ (1 - 2 * (1 / p)) * 2 ^ (1 - 2 * (1 / p))) ≤ 4 * stripK * p ^ 2 := by
  have hs0 : 0 < 1 / p := by positivity
  have h := strip_poly hp0 hs4
  have h2 : (2 : ℝ) ^ (1 - 2 * (1 / p)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
  have h0 : 0 ≤ stripC (1 / p) * 2 ^ (1 - 2 * (1 / p)) := by
    have := stripC_pos (1 / p)
    positivity
  calc stripC (1 / p) * (2 ^ (1 - 2 * (1 / p)) * 2 ^ (1 - 2 * (1 / p))) =
        stripC (1 / p) * 2 ^ (1 - 2 * (1 / p)) * 2 ^ (1 - 2 * (1 / p)) := by ring
    _ ≤ 2 * stripK * p ^ 2 * 2 := mul_le_mul h h2 (by positivity) (by
          have := stripK_pos; positivity)
    _ = _ := by ring

/-- Proposition 4.7 for the frequency row. -/
theorem summed_freq (μ : Micro) (b : Bath) {bf : ℝ} (hbf : 0 < bf) {cf : ℂ} (hcf : cf ≠ 0)
    {γ : ℝ → ℝ} (hγ : ∀ x, 0 ≤ γ x)
    (hbd : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C) {a : ℝ}
    (ha : 0 < a) (haγ : ∀ x ∈ Icc (-1:ℝ) 1, a ≤ γ x)
    (hfilt : b.filter = .frequency bf hbf cf hcf γ hγ hbd) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 1 / s₀ (uniformBounds μ) ≤ p →
      ∀ (L : ℕ) (Vtx : Type) [Fintype Vtx] [DecidableEq Vtx] (periodic : Bool)
        (loc : Vtx → Point μ L) (d : Sites Vtx) (h : Interaction d),
      LocalBounds μ L periodic loc h → 1 ≤ L →
      ∀ (F : Tests d) (M : ℝ → SuperC (Config d)) (R : Propagator (Config d)),
      Dynamics b μ.β (energy h) F M R → ∀ T : ℝ, 0 < T →
      ∀ ρ : Op (Config d × Config d), State ρ → ρ.PosDef →
      ∃ t ∈ Icc (0:ℝ) T, ∃ V : Rotations (μ.β • energy h),
        Ancilla.jointTests p F (μ.β • energy h) (extend (rotMap V) (extend (R t 0) ρ)) ≤
          C₁ * p ^ 2 * (L : ℝ) ^ μ.D * T ^ (-(2 / p)) := by
  set bd := uniformBounds μ
  obtain ⟨Crem, hCrem, hrem⟩ := remove_freq bd μ.β hbf
  set a₀ := (μ.dim : ℝ) ^ 2 with ha₀
  set c₁ := b.cd * Real.exp (-(2 * Real.pi)) with hc₁def
  have hc₁ : 0 < c₁ := mul_pos b.pos (Real.exp_pos _)
  set c₂ := ‖cf‖ ^ 2 * a with hc₂def
  have hc₂ : 0 < c₂ := mul_pos (pow_pos (norm_pos_iff.mpr hcf) 2) ha
  set c := c₁ * c₂ with hcdef
  have hc : 0 < c := mul_pos hc₁ hc₂
  set K := (μ.occupancy : ℝ) * (μ.dim : ℝ) ^ 2 with hKdef
  set A := allowance μ / c with hAdef
  have hA : 0 ≤ A := div_nonneg (allowance_pos μ).le hc.le
  have hK0 : 0 ≤ K := by positivity
  have hSK := stripK_pos
  have hm1 : (1 : ℝ) ≤ max 1 a₀ := le_max_left _ _
  refine ⟨Crem * (4 * stripK * max 1 a₀ ^ 2) * max 1 K * max 1 A, by positivity, ?_⟩
  intro p hp L Vtx _ _ periodic loc d h hl hL F M R hd T hT ρ hρ hpd
  have hs0' := s0_pos bd
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hs : 1 / p ≤ s₀ bd := (one_div_le hp0 hs0').mpr hp
  have hs0 : 0 < 1 / p := by positivity
  have hs4 : 1 / p ≤ 1/4 := hs.trans (s0_le bd)
  have hs2 : 1 / p < 1/2 := by linarith
  have := config_ne d
  obtain ⟨t, ht, hreg, hst, hpdt, hprod⟩ := pick_time hl hd hT hρ hpd
  obtain ⟨V, hV⟩ := freq_tests_at hs0 hs2 (stripC_pos _) (strip_explicit hs0 hs2) Vtx d
    (Config d) b bf hbf cf hcf γ hγ hbd a ha haγ hfilt μ.β (energy h) F (M t) (path R ρ t)
    (energy_herm h μ.β) hreg hd.finite hst hpdt
  refine ⟨t, Ioo_subset_Icc_self ht, V, ?_⟩
  obtain ⟨W, hw, _, he⟩ := extend_rot (A := Config d) (energy_herm h μ.β) V
  have hσ : (extend (rotMap V) (path R ρ t)).PosDef := by
    rw [he]
    exact QIT.posDef_unitary_conj ⟨W, hw⟩ hpdt
  have hR := hrem Vtx d h (Config d) F (extend (rotMap V) (path R ρ t)) (1 / p) hl.toBounded
    hs0 hs
  have hJT := jointTests_letters (𝒜 := Config d) hσ hp0 F (μ.β • energy h)
  have hN : 0 < (L : ℝ) ^ μ.D := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hP0 := (cost_budget (A := Config d) (energy_herm h μ.β) hreg hst hpdt).1
  set C' := stripC (1 / p) * (2 ^ (1 - 2 * (1 / p)) * 2 ^ (1 - 2 * (1 / p))) with hC'def
  have hC'0 : 0 ≤ C' := by have := stripC_pos (1 / p); positivity
  set M₀ := C' * max 1 a₀ ^ 2 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hg : ∀ q : (Σ x : Vtx, Labels d x),
      C' * ‖letter F q.1 q.2‖ ^ (2 - 4 * (1 / p)) ≤ M₀ := by
    intro q
    have hw0 : 0 ≤ ‖letter F q.1 q.2‖ := norm_nonneg _
    have hwa : ‖letter F q.1 q.2‖ ≤ max 1 a₀ := by
      refine le_trans ?_ (le_max_right _ _)
      refine (letter_bound F q.1 q.2).trans ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hl.2.1 q.1).1) 2
    have h1 : ‖letter F q.1 q.2‖ ^ (2 - 4 * (1 / p)) ≤ max 1 a₀ ^ (2 - 4 * (1 / p)) :=
      Real.rpow_le_rpow hw0 hwa (by linarith)
    have h2 : max 1 a₀ ^ (2 - 4 * (1 / p)) ≤ max 1 a₀ ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hC'0
  have hX := holder_count (fun q : (Σ x : Vtx, Labels d x) =>
    C' * ‖letter F q.1 q.2‖ ^ (2 - 4 * (1 / p))) hM₀0 hg (q := 2 * (1 / p)) (by linarith)
  rw [Fintype.sum_sigma] at hX
  have hQ : production (μ.β • energy h) (M t) (path R ρ t) / c ≤ A * (L : ℝ) ^ μ.D / T := by
    rw [hAdef, div_le_iff₀ hc]
    calc production (μ.β • energy h) (M t) (path R ρ t) ≤ allowance μ * (L : ℝ) ^ μ.D / T :=
          hprod
      _ = allowance μ / c * (L : ℝ) ^ μ.D / T * c := by field_simp
  have hnum := num_bound (Nc := (Fintype.card (Σ x : Vtx, Labels d x) : ℝ)) (Nat.cast_nonneg _)
    hM₀0 hs0 hs2 hCrem.le (div_nonneg hP0 hc.le) hA hN hT hQ hK0 (letters_card hl) hX
  have hfin : Crem * M₀ * max 1 K * max 1 A * (L : ℝ) ^ μ.D * T ^ (-(2 * (1 / p))) ≤
      Crem * (4 * stripK * max 1 a₀ ^ 2) * max 1 K * max 1 A * p ^ 2 * (L : ℝ) ^ μ.D *
        T ^ (-(2 / p)) := by
    have e : -(2 * (1 / p)) = -(2 / p) := by ring
    rw [e]
    have hM : M₀ ≤ 4 * stripK * max 1 a₀ ^ 2 * p ^ 2 := by
      calc M₀ = C' * max 1 a₀ ^ 2 := rfl
        _ ≤ 4 * stripK * p ^ 2 * max 1 a₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (strip_poly2 hp0 hs4) (by positivity)
        _ = _ := by ring
    have hT0 : 0 ≤ T ^ (-(2 / p)) := Real.rpow_nonneg hT.le _
    calc Crem * M₀ * max 1 K * max 1 A * (L : ℝ) ^ μ.D * T ^ (-(2 / p))
        ≤ Crem * (4 * stripK * max 1 a₀ ^ 2 * p ^ 2) * max 1 K * max 1 A * (L : ℝ) ^ μ.D *
            T ^ (-(2 / p)) := by gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  change ENNReal.ofReal (Ancilla.jointTests p F (μ.β • energy h)
    (extend (rotMap V) (path R ρ t))) ≤ _
  rw [hJT]
  calc _ ≤ _ := hR
    _ ≤ ENNReal.ofReal Crem * ((∑ x, ∑ j, ENNReal.ofReal (C' *
          ‖letter F x j‖ ^ (2 - 4 * (1 / p))) ^
            (1 / (1 - 2 * (1 / p)))) ^ (1 - 2 * (1 / p)) *
          ENNReal.ofReal (production (μ.β • energy h) (M t) (path R ρ t) / c) ^ (2 * (1 / p))) := by
        refine mul_le_mul_of_nonneg_left (hV.trans (le_of_eq ?_)) zero_le
        rw [hcdef, ← div_div, ENNReal.ofReal_div_of_pos hc₂, ENNReal.ofReal_div_of_pos hc₁]
    _ ≤ _ := hnum
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

/-- Proposition 4.7 (summed local tests), for either filter row. -/
theorem summed_tests (μ : Micro) (b : Bath) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 1 / s₀ (uniformBounds μ) ≤ p →
      ∀ (L : ℕ) (Vtx : Type) [Fintype Vtx] [DecidableEq Vtx] (periodic : Bool)
        (loc : Vtx → Point μ L) (d : Sites Vtx) (h : Interaction d),
      LocalBounds μ L periodic loc h → 1 ≤ L →
      ∀ (F : Tests d) (M : ℝ → SuperC (Config d)) (R : Propagator (Config d)),
      Dynamics b μ.β (energy h) F M R → ∀ T : ℝ, 0 < T →
      ∀ ρ : Op (Config d × Config d), State ρ → ρ.PosDef →
      ∃ t ∈ Icc (0:ℝ) T, ∃ V : Rotations (μ.β • energy h),
        Ancilla.jointTests p F (μ.β • energy h) (extend (rotMap V) (extend (R t 0) ρ)) ≤
          C₁ * p ^ 2 * (L : ℝ) ^ μ.D * T ^ (-(2 / p)) := by
  rcases hf : b.filter with ⟨bt, hbt⟩ | ⟨bf, hbf, cf, hcf, γ, hγ, hbd⟩
  · exact summed_time μ b hbt hf
  · obtain ⟨a, _, ha, hab⟩ := hbd
    exact summed_freq μ b hbf hcf hγ _ ha (fun x hx => (hab x hx).1) hf

end Barrier.Production
