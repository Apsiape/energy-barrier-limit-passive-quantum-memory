import Barrier.SourceSplit

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


structure Weights (h : Interaction d) (F : Finset S) (w : S → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  exterior : ∀ x ∈ F, w x = 1
  ratio : ∀ i, ∀ x ∈ h.supp i, ∀ y ∈ h.supp i, w y ≤ Real.exp 1 * w x

def scale (a : Bounds) : ℝ := multiplier a * (2*a.J₀) * (a.m₀ * Real.exp 1)

def velocity (a : Bounds) : ℝ := 2*a.I₀*scale a

theorem scale_pos (a : Bounds) : 0 < scale a := by
  have hj := zero_lt_one.trans_le a.hJ
  have hm : 0 < a.m₀ := a.hm
  have := multiplier_pos a
  unfold scale
  positivity

theorem velocity_pos (a : Bounds) : 0 < velocity a := by
  have hi : 0 < a.I₀ := a.hI
  have := scale_pos a
  unfold velocity
  positivity

theorem weight_sum (ha : ActiveBound a β h) (hw : Weights h F w) {i : Fin h.count} {x : S}
    (hx : x ∈ h.supp i) :
    ∑ y ∈ h.supp i, w y ≤ (a.m₀ * Real.exp 1) * w x := by
  apply (Finset.sum_le_sum fun y hy => hw.ratio i x hx y hy).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (ha.2 i).1) (Real.exp_pos _).le) (hw.pos _).le

theorem comm_local (ha : ActiveBound a β h) {i : Fin h.count} {x : S} (hx : x ∈ h.supp i)
    {O : Alg d} (ho : Supported d {x} O) (hu : O ∈ unitary (Alg d)) :
    Supported d (h.supp i) (bracket O (β • h.term i)) ∧ ‖bracket O (β • h.term i)‖ ≤ 2*a.J₀ := by
  have := config_ne d
  have he := support_mono ho (Finset.singleton_subset_iff.mpr hx)
  have ht := support_scalar (H := h.term i) (h.localTerm i) β
  refine ⟨supported_sub (support_prod he ht) (support_prod ht he),?_⟩
  apply (bracket_norm _ _).trans
  rw [CStarRing.norm_of_mem_unitary hu,mul_one]
  exact mul_le_mul_of_nonneg_left (ha.2 i).2 (by norm_num)

theorem local_scale_le (ha : ActiveBound a β h) (hw : Weights h F w)
    {i : Fin h.count} {x : S} (hx : x ∈ h.supp i)
    {Z : Alg d} (hz : ‖Z‖ ≤ 2*a.J₀) (hc : 0 ≤ c) :
    multiplier a * ‖Z‖ * (c * ∑ y ∈ h.supp i, w y) ≤
      scale a * c * w x := by
  have hp := multiplier_pos a
  have hj := zero_le_one.trans a.hJ
  have hw' : 0 ≤ ∑ y ∈ h.supp i, w y := Finset.sum_nonneg fun _ _ => (hw.pos _).le
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz hp.le)
    (mul_le_mul_of_nonneg_left (weight_sum ha hw hx) hc) (by positivity) (by positivity)).trans_eq
  unfold scale
  ring

end Propagation
end Barrier

