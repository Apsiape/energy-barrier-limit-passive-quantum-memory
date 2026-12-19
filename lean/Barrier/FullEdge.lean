import Barrier.LargeBox
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Interval
namespace Barrier.Strip

theorem full_edge {f : ℂ → ℂ} {x : ℝ} (hf : Differentiable ℂ f)
    (h0 : f 0 = 1) (hd : HasDerivAt f (-(x:ℂ)) 0)
    (hb : ∃ b : ℝ, ∀ z ∈ band, ‖f z‖ ≤ b) (hx : 0 ≤ x)
    (hl : ∀ z : ℂ, z.re = 0 → (f z).re ≤ 1)
    (hr : ∀ t, 0 ≤ 1 - (f (edgePoint t)).re) :
    Integrable (fun t => (1 - (f (edgePoint t)).re) / Real.cosh (π*t)^2) ∧
    (∫ t, (1 - (f (edgePoint t)).re) / Real.cosh (π*t)^2) ≤ 2 * (x/π) := by
  let g (t : ℝ) := (regular f x (line (1/2) t)).re
  have he : g = fun t => (1 - (f (edgePoint t)).re) / Real.cosh (π*t)^2 := by
    ext t
    unfold g
    rw [right_regular h0 hd,show line (1/2) t = edgePoint t from
      Complex.ext (line_re _ _) (line_im _ _)]
  rw [← he]
  have hh := regular_holo hf x
  have hc : Continuous g :=
    Complex.continuous_re.comp (line_cont hh (show (1/2:ℝ) ∈ Icc 0 (1/2) by norm_num))
  have hp (t) : 0 ≤ g t := by
    rw [he]
    exact div_nonneg (hr t) (sq_nonneg _)
  obtain ⟨b,hb⟩ := hb
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T : ℝ in atTop, (∫ t in -T..T, g t) ≤ 2 * (x/π) + ε := by
    filter_upwards [eventually_ge_atTop 1,horizontal_large h0 hd hb hx hε] with T ht hs
    rw [add_comm]
    exact whole_box hh ht hs (fun _ hu => left_regular h0 hd hl hu)
  have ha : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hi : Integrable g := by
    apply integrable_of_intervalIntegral_norm_bounded (2*(x/π)+1)
      (fun _ => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ha tendsto_id
    simp only [Real.norm_eq_abs,abs_of_nonneg (hp _),id_eq]
    exact h 1 one_pos
  refine ⟨hi,le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral hi ha tendsto_id) (h ε hε)

end Barrier.Strip

