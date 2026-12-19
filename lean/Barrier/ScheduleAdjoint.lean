import Barrier.ScheduleBounded

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Schedule
open Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


variable {Λ : Alg d → Alg d → Alg d → Prop}


variable {φ : Alg d →L[ℂ] ℂ}

def reflectTest (φ : Alg d →L[ℂ] ℂ) : Alg d →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => star (φ Aᴴ)
    map_add' := by intros; simp
    map_smul' := by intros; simp
  }

theorem reflect_norm (φ : Alg d →L[ℂ] ℂ) (A : Alg d) :
    ‖reflectTest φ A‖ = ‖φ Aᴴ‖ := norm_star _

theorem reflect_valid (hv : Valid F X M φ) : Valid X F M (reflectTest φ) := by
  constructor
  · intro A
    rw [reflect_norm]
    exact (hv.bound _).trans_eq (by rw [show ‖Aᴴ‖ = ‖A‖ from norm_star A])
  intro A B ha hb
  rw [reflect_norm,Matrix.conjTranspose_mul]
  apply (hv.atom _ _ (support_adj hb) (support_adj ha)).trans_eq
  rw [show ‖Aᴴ‖ = ‖A‖ from norm_star A,show ‖Bᴴ‖ = ‖B‖ from norm_star B,mul_comm]

theorem adj_cost (hu : Cost X F M U c) : Cost F X M Uᴴ c := by
  intro φ hv
  rw [← reflect_norm]
  exact hu _ (reflect_valid hv)

theorem product_cost (hx : Disjoint X F) (hm : 0 ≤ M) (hv : Product d Y V)
    (hu : Cost X F M U c) : Cost X F M (V*U) c := by
  have := config_ne d
  induction hv with
  | empty => simpa
  | insert _ hs hv _ ih =>
    rw [Matrix.mul_assoc]
    intro φ hφ
    exact ih _ (hφ.site hm hx (CStarRing.norm_of_mem_unitary hv).le hs)

theorem multiply (hx : Disjoint X F) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hv : Block.ProductBound V b) (hu : Cost X F M U c) : Cost X F M (V*U) (b*c) := by
  intro φ hφ
  exact hv (post φ U) c hc fun _ _ hp => product_cost hx hm hp hu _ hφ

theorem adj_ordered (h : Plan (Lists a d X F w) t U R V W)
    (hw : ∀ x, 0 < w x) (hm : 0 ≤ M) (hx : Disjoint X F) :
    Cost F X M (Uᴴ-Rᴴ*W*Vᴴ) (Real.exp (Propagation.rate a X w t*t)-1) := by
  simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using adj_cost (ordered h hw hm hx)

theorem adj_full (h : Plan (Lists a d X F w) t U R V W)
    (hw : ∀ x, 0 < w x) (hm : 0 ≤ M) (hx : Disjoint X F) :
    Cost F X M Uᴴ (Real.exp (Propagation.rate a X w t*t)) := by
  have ht := (h.run F).time
  apply adj_cost
  simpa only [one_mul] using envelope a d hw hm hx ht (h.run F) le_rfl

theorem corrected (h : Plan (Lists a d X F w) t U R V W)
    (hw : ∀ x, 0 < w x) (hm : 0 ≤ M) (hx : Disjoint X F)
    (he : Block.ProductBound (P-1) c) :
    Cost F X M (P*Uᴴ-Rᴴ*W*Vᴴ) ((1+c)*Real.exp (Propagation.rate a X w t*t)-1) := by
  have ha := (multiply hx.symm hm (Real.exp_pos _).le he (adj_full h hw hm hx)).add
    (adj_ordered h hw hm hx)
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_add_sub_cancel,
    show c*Real.exp (Propagation.rate a X w t*t)+(Real.exp (Propagation.rate a X w t*t)-1) =
      (1+c)*Real.exp (Propagation.rate a X w t*t)-1 by ring] at ha

end Schedule
end Barrier


