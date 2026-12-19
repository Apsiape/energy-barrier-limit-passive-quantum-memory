import Barrier.KimDistance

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


/-- Bounds on the test itself are only used to start the iteration. -/
structure Valid (X F : Finset S) (M : ℝ) (φ : Alg d →L[ℂ] ℂ) : Prop where
  bound : ∀ A, ‖φ A‖ ≤ M*‖A‖
  atom : ∀ L R, Supported d Xᶜ L → Supported d Fᶜ R → ‖φ (L*R)‖ ≤ ‖L‖ * ‖R‖

def Cost (X F : Finset S) (M : ℝ) (T : Alg d) (c : ℝ) :=
  ∀ φ : Alg d →L[ℂ] ℂ, Valid X F M φ → ‖φ T‖ ≤ c

variable {φ : Alg d →L[ℂ] ℂ}

def pre (φ : Alg d →L[ℂ] ℂ) (H : Alg d) :=
  φ.comp (ContinuousLinearMap.mul ℂ _ H)

def post (φ : Alg d →L[ℂ] ℂ) (H : Alg d) :=
  φ.comp ((ContinuousLinearMap.mul ℂ _).flip H)

theorem Cost.mono {b : ℝ} (h : Cost X F M T c) (he : c ≤ b) :
    Cost X F M T b := fun φ hφ => (h φ hφ).trans he

theorem Valid.pre_bound (h : Valid X F M φ) (hm : 0 ≤ M) (hu : ‖U‖ ≤ 1) (A : Alg d) :
    ‖pre φ U A‖ ≤ M*‖A‖ :=
  (h.bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)) hm)

theorem Valid.left (h : Valid X F M φ) (hm : 0 ≤ M) (hu : ‖U‖ ≤ 1)
    (hs : Supported d Xᶜ U) : Valid X F M (pre φ U) := by
  refine ⟨h.pre_bound hm hu,fun L R hL hR => ?_⟩
  change ‖φ (U*(L*R))‖ ≤ _
  rw [← Matrix.mul_assoc]
  exact (h.atom _ _ (support_prod hs hL) hR).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)) (norm_nonneg _))

theorem Valid.right (h : Valid X F M φ) (hm : 0 ≤ M) (hu : ‖U‖ ≤ 1)
    (hs : Supported d Fᶜ U) : Valid X F M (post φ U) := by
  refine ⟨fun A => (h.bound (A*U)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) hm),fun L R hL hR => ?_⟩
  change ‖φ (L*R*U)‖ ≤ _
  rw [Matrix.mul_assoc]
  exact (h.atom _ _ hL (support_prod hR hs)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) (norm_nonneg _))

theorem Valid.site (h : Valid X F M φ) (hm : 0 ≤ M) (hx : Disjoint X F)
    {x : S} (hu : ‖U‖ ≤ 1) (hs : Supported d {x} U) : Valid X F M (pre φ U) := by
  by_cases e : x ∈ X
  · have hs' : Supported d X U := support_mono hs (Finset.singleton_subset_iff.mpr e)
    have hs'' : Supported d Fᶜ U := support_mono hs' (Finset.subset_compl_iff_disjoint_right.mpr hx)
    refine ⟨h.pre_bound hm hu,fun L R hL hR => ?_⟩
    change ‖φ (U*(L*R))‖ ≤ _
    rw [← Matrix.mul_assoc,(commute_outside hs' hL).eq,Matrix.mul_assoc]
    exact (h.atom _ _ hL (support_prod hs'' hR)).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)) (norm_nonneg _))
  exact h.left hm hu (support_mono hs (by simpa using e))

theorem cost_one (d : Sites S) (X F : Finset S) (M : ℝ) : Cost X F M (1 : Alg d) 1 := by
  have := config_ne d
  intro φ hφ
  have hs (Y : Finset S) : Supported d Y (1 : Alg d) :=
    support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
  simpa using hφ.atom _ _ (hs _) (hs _)

end Propagation
end Barrier

