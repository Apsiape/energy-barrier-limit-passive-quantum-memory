import Barrier.FreqTests
import Barrier.ScanUniform

/-! The vector part of Lemma 4.6 (removing the Gaussian filters) of the cited production
estimate. For a finite family of matrices, `vnorm p W` is the Euclidean sum of the Schatten
p-norms. A differentiable family whose derivative is bounded by c times its own size grows at
most like e^{c|t|} (Gronwall on both sides of zero). A norming dual family turns it into a
scalar signal in the compact family `Scan.family (1 + c)`, with every dual pairing bounded by
the vector norm. -/

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open TwoD TwoD.B
namespace Barrier.Production
set_option linter.unusedSectionVars false

open Schatten

variable {I κ : Type} [Fintype I] [Fintype κ] [DecidableEq κ]

/-- The Euclidean sum of Schatten norms of a finite family. -/
def vnorm (p : ℝ) (W : I → Op κ) : ℝ := Real.sqrt (∑ j, sn p (W j) ^ 2)

theorem vnorm_nonneg (p : ℝ) (W : I → Op κ) : 0 ≤ vnorm p W := Real.sqrt_nonneg _

theorem vnorm_sq (p : ℝ) (W : I → Op κ) : vnorm p W ^ 2 = ∑ j, sn p (W j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Minkowski's inequality for finite families in the Euclidean norm. -/
theorem sqrt_sum_add_le (u v : I → ℝ) :
    Real.sqrt (∑ j, (u j + v j) ^ 2) ≤
      Real.sqrt (∑ j, u j ^ 2) + Real.sqrt (∑ j, v j ^ 2) := by
  set A := Real.sqrt (∑ j, u j ^ 2)
  set B := Real.sqrt (∑ j, v j ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ j, u j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs : ∑ j, u j * v j ≤ A * B := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e : ∑ j, (u j + v j) ^ 2 = ∑ j, u j ^ 2 + 2 * ∑ j, u j * v j + ∑ j, v j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc Real.sqrt (∑ j, (u j + v j) ^ 2) ≤ Real.sqrt ((A + B) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [e]
        nlinarith
    _ = A + B := Real.sqrt_sq (add_nonneg hA hB)

theorem sqrt_sum_mono {u v : I → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) :
    Real.sqrt (∑ j, u j ^ 2) ≤ Real.sqrt (∑ j, v j ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hu j) (huv j) 2)

variable {p : ℝ}

theorem vnorm_add (hp : 1 < p) (W W' : I → Op κ) :
    vnorm p (W + W') ≤ vnorm p W + vnorm p W' := by
  unfold vnorm
  refine (sqrt_sum_mono (fun j => nonneg p _) (fun j => ?_)).trans
    (sqrt_sum_add_le (fun j => sn p (W j)) (fun j => sn p (W' j)))
  exact sn_add hp (W j) (W' j)

theorem vnorm_sub_le (hp : 1 < p) (W W' : I → Op κ) :
    vnorm p W - vnorm p W' ≤ vnorm p (W - W') := by
  have h := vnorm_add hp (W - W') W'
  rw [sub_add_cancel] at h
  linarith

theorem vnorm_smul (hp : 1 < p) (c : ℝ) (W : I → Op κ) :
    vnorm p (c • W) = |c| * vnorm p W := by
  unfold vnorm
  have e : ∑ j, sn p ((c • W) j) ^ 2 = c ^ 2 * ∑ j, sn p (W j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, sn_smul hp, mul_pow, sq_abs]
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem vnorm_cont (hp : 1 < p) : Continuous (vnorm p (I := I) (κ := κ)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    ((sn_cont hp).comp (continuous_apply j)).pow 2)

/-- Gronwall forward in time for the Euclidean sum of Schatten norms. -/
theorem vec_gronwall_fwd (hp : 1 < p) {V V' : ℝ → I → Op κ} {c : ℝ}
    (hd : ∀ t j, HasDerivAt (fun u => V u j) (V' t j) t)
    (hb : ∀ t, vnorm p (V' t) ≤ c * vnorm p (V t)) {t : ℝ} (ht : 0 ≤ t) :
    vnorm p (V t) ≤ vnorm p (V 0) * Real.exp (c * t) := by
  have hV : Continuous V := continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun u => (hd u j).continuousAt
  set f := fun u => vnorm p (V u)
  have hfc : Continuous f := (vnorm_cont hp).comp hV
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f)
    (f' := fun u => vnorm p (V' u)) (δ := f 0) (K := c) (ε := 0) (a := 0) (b := t)
    hfc.continuousOn ?_ le_rfl (fun x _ => by simpa using hb x) t ⟨ht, le_rfl⟩
  · rw [gronwallBound_ε0, sub_zero] at key
    exact key
  intro x _ r hr
  have hsl : Tendsto (fun z => slope V x z) (𝓝[≠] x) (𝓝 (V' x)) := by
    rw [tendsto_pi_nhds]
    intro j
    have h := (hd x j).tendsto_slope
    refine h.congr fun z => ?_
    simp only [slope_def_module, Pi.smul_apply, Pi.sub_apply]
  have hn : Tendsto (fun z => vnorm p (slope V x z)) (𝓝[≠] x) (𝓝 (vnorm p (V' x))) :=
    ((vnorm_cont hp).tendsto _).comp hsl
  have hev : ∀ᶠ z in 𝓝[>] x, vnorm p (slope V x z) < r :=
    nhdsWithin_mono x (fun z (hz : x < z) => ne_of_gt hz) (hn.eventually (gt_mem_nhds hr))
  have hpos : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
  refine (hev.and hpos).frequently.mono ?_
  rintro z ⟨hz, hxz⟩
  have hz0 : 0 < z - x := by linarith
  calc (z - x)⁻¹ * (f z - f x) ≤ (z - x)⁻¹ * vnorm p (V z - V x) :=
        mul_le_mul_of_nonneg_left (by simpa [f] using vnorm_sub_le hp (V z) (V x))
          (inv_nonneg.mpr hz0.le)
    _ = vnorm p (slope V x z) := by
        rw [slope_def_module, vnorm_smul hp, abs_of_pos (inv_pos.mpr hz0)]
    _ < r := hz

/-- Gronwall on both sides of zero. -/
theorem vec_gronwall (hp : 1 < p) {V V' : ℝ → I → Op κ} {c : ℝ}
    (hd : ∀ t j, HasDerivAt (fun u => V u j) (V' t j) t)
    (hb : ∀ t, vnorm p (V' t) ≤ c * vnorm p (V t)) (t : ℝ) :
    vnorm p (V t) ≤ vnorm p (V 0) * Real.exp (c * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact vec_gronwall_fwd hp hd hb ht
  · let W : ℝ → I → Op κ := fun u => V (-u)
    let W' : ℝ → I → Op κ := fun u => (-1 : ℝ) • V' (-u)
    have hdW : ∀ u j, HasDerivAt (fun v => W v j) (W' u j) u := fun u j => by
      have h := (hd (-u) j).scomp u (hasDerivAt_neg u)
      simpa [W, W', Function.comp_def] using h
    have hbW : ∀ u, vnorm p (W' u) ≤ c * vnorm p (W u) := fun u => by
      rw [vnorm_smul hp]
      simpa using hb (-u)
    have h := vec_gronwall_fwd hp hdW hbW (t := -t) (by linarith)
    rw [abs_of_nonpos ht]
    simpa [W] using h

/-- A norming dual family for the Euclidean sum of Schatten norms. -/
theorem dual_family (hp : 1 < p) (V0 : I → Op κ) (hV : 0 < vnorm p V0) :
    ∃ Y : I → Op κ, (∑ j, trace (V0 j * Y j)) = (vnorm p V0 : ℂ) ∧
      ∀ W : I → Op κ, ‖∑ j, trace (W j * Y j)‖ ≤ vnorm p W := by
  have hpq := Real.HolderConjugate.conjExponent hp
  choose Z hZa hZt using fun j => trace_witness hpq (V0 j)
  set N := vnorm p V0 with hN
  have hN2 := vnorm_sq p V0
  rw [← hN] at hN2
  have hc0 : ∀ j, 0 ≤ sn p (V0 j) / N := fun j => div_nonneg (nonneg _ _) hV.le
  refine ⟨fun j => ((sn p (V0 j) / N : ℝ) : ℂ) • Z j, ?_, ?_⟩
  · simp only [Matrix.mul_smul, trace_smul, hZt, smul_eq_mul]
    have h : ∑ j, sn p (V0 j) / N * sn p (V0 j) = N := by
      calc ∑ j, sn p (V0 j) / N * sn p (V0 j) = (∑ j, sn p (V0 j) ^ 2) / N := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = N := by rw [← hN2]; field_simp
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at h' ⊢
    exact h'
  · intro W
    have hs : ∑ j, (sn p (V0 j) / N) ^ 2 = 1 := by
      calc ∑ j, (sn p (V0 j) / N) ^ 2 = (∑ j, sn p (V0 j) ^ 2) / N ^ 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by rw [← hN2]; field_simp
    calc ‖∑ j, trace (W j * (((sn p (V0 j) / N : ℝ) : ℂ) • Z j))‖
        ≤ ∑ j, ‖trace (W j * (((sn p (V0 j) / N : ℝ) : ℂ) • Z j))‖ := norm_sum_le _ _
      _ = ∑ j, sn p (V0 j) / N * ‖trace (W j * Z j)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hc0 j)]
      _ ≤ ∑ j, sn p (V0 j) / N * sn p (W j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (trace_atom hpq (W j) (hZa j)) (hc0 j)
      _ ≤ Real.sqrt (∑ j, (sn p (V0 j) / N) ^ 2) * Real.sqrt (∑ j, sn p (W j) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = vnorm p W := by rw [hs, Real.sqrt_one, one_mul]; rfl

/-- The scalar signal of a vector with a derivative bound lies in the compact family. -/
theorem signal_family (hp : 1 < p) {V V' : ℝ → I → Op κ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ t j, HasDerivAt (fun u => V u j) (V' t j) t)
    (hb : ∀ t, vnorm p (V' t) ≤ c * vnorm p (V t)) (hV : 0 < vnorm p (V 0)) :
    ∃ Y : I → Op κ, (∀ W : I → Op κ, ‖∑ j, trace (W j * Y j)‖ ≤ vnorm p W) ∧
      (fun t => (∑ j, trace (V t j * Y j)) / (vnorm p (V 0) : ℂ)) ∈ Scan.family (1 + c) := by
  obtain ⟨Y, h0, hY⟩ := dual_family hp (V 0) hV
  refine ⟨Y, hY, ?_⟩
  set N := vnorm p (V 0)
  have hN : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  set g : ℝ → ℂ := fun t => (∑ j, trace (V t j * Y j)) / (N : ℂ)
  have hg : ∀ t, HasDerivAt g ((∑ j, trace (V' t j * Y j)) / (N : ℂ)) t := by
    intro t
    have hs : HasDerivAt (fun u => ∑ j, trace (V u j * Y j)) (∑ j, trace (V' t j * Y j)) t := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((trCLM κ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((hd t j).mul_const (Y j)))
      simpa [trCLM] using h
    exact hs.div_const _
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  apply Scan.family_of_deriv (by linarith) hgd
  · intro t
    rw [(hg t).deriv, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hV.le]
    have h1 := hY (V t)
    have h2 := hY (V' t)
    have hg1 := vec_gronwall hp hd hb t
    have he : 0 ≤ Real.exp (c * |t|) := (Real.exp_pos _).le
    have he' : Real.exp (c * |t|) ≤ Real.exp ((1 + c) * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))
    rw [← add_div, div_le_iff₀ hV]
    calc ‖∑ j, trace (V t j * Y j)‖ + ‖∑ j, trace (V' t j * Y j)‖
        ≤ vnorm p (V t) + c * vnorm p (V t) := add_le_add h1 (h2.trans (hb t))
      _ = (1 + c) * vnorm p (V t) := by ring
      _ ≤ (1 + c) * (N * Real.exp (c * |t|)) :=
          mul_le_mul_of_nonneg_left hg1 (by linarith)
      _ ≤ (1 + c) * Real.exp ((1 + c) * |t|) * N := by
          rw [mul_comm N, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by linarith)) hV.le
  · have : g 0 = 1 := by
      change (∑ j, trace (V 0 j * Y j)) / (N : ℂ) = 1
      rw [h0, div_self hN]
    rw [this, norm_one]
    norm_num

end Barrier.Production
