import Barrier.Rows

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ W : Op S}

/-- A coherent record with visible basis A, traced label I and final memory S. -/
def recState (θ : Op S) (F : A × I → Op S) : Op A := Matrix.of fun a b =>
  ∑ i, trace (F (a,i) * θ * (F (b,i))ᴴ)

def recVec (W : Op S) (F : A × I → Op S) : Matrix A (I × S × S) ℂ :=
  Matrix.of fun a p => (F (a,p.1) * W) p.2.1 p.2.2

theorem rec_gram (hw : W * Wᴴ = θ) (F G : A × I → Op S) (a b : A) :
    (recVec W F * (recVec W G)ᴴ) a b =
      ∑ i, trace (F (a,i) * θ * (G (b,i))ᴴ) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : F (a,i) * θ * (G (b,i))ᴴ = F (a,i) * W * (G (b,i) * W)ᴴ := by
    rw [← hw,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,Fintype.sum_prod_type]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,recVec,of_apply]

theorem rec_factor (hw : W * Wᴴ = θ) (F : A × I → Op S) :
    recVec W F * (recVec W F)ᴴ = recState θ F := by
  ext a b
  exact rec_gram hw F F a b

theorem rec_trace (θ : Op S) (F : A × I → Op S) :
    trace (recState θ F) = ∑ x, trace (F x * θ * (F x)ᴴ) := by
  rw [Fintype.sum_prod_type]
  rfl

theorem rec_state (h : State θ) {F : A × I → Op S} (p : Stationary θ F) :
    State (recState θ F) := by
  constructor
  · have hw : CFC.sqrt θ * (CFC.sqrt θ)ᴴ = θ := by
      rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]
    rw [← rec_factor hw]
    exact posSemidef_self_mul_conjTranspose _
  · rw [rec_trace,← trace_sum,p.fixed,h.2]

theorem variation_gram {ρ σ : Op A} {X Y : Matrix A I ℂ}
    (h : State ρ) (g : State σ) (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ = σ) :
    variation ρ σ ≤ Real.sqrt (overlap (X-Y) (X-Y)) := by
  apply (variation_le_purified h g).trans
  have hc := overlap_le h g hx hy
  rw [purified,overlap_sub_left,overlap_sub_right,overlap_sub_right,overlap_symm Y X,
    overlap_unit h hx,overlap_unit g hy]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - fidelity ρ σ)]

theorem variation_rec (hw : W * Wᴴ = θ) {F G : A × I → Op S}
    (h : State (recState θ F)) (g : State (recState θ G)) :
    variation (recState θ F) (recState θ G) ≤ weight θ (fun x => F x - G x) := by
  apply (variation_gram h g (rec_factor hw F) (rec_factor hw G)).trans_eq
  have he : recVec W F - recVec W G = recVec W (fun x => F x - G x) := by
    ext
    simp [recVec,Matrix.sub_mul]
  rw [he,overlap,trace_mul_comm,rec_factor hw,rec_trace,Complex.re_sum]
  rfl

def pairK (P : A × A → Op S) (Q : B × B → Op S)
    (x : (A × B) × (A × B)) := Q (x.1.2,x.2.2) * P (x.1.1,x.2.1)

def pairOut (θ : Op S) (P : A × A → Op S) (Q : B × B → Op S) :=
  recState θ (pairK P Q)

theorem pair_state (h : State θ) {P : A × A → Op S} {Q : B × B → Op S}
    (p : Stationary θ P) (q : Stationary θ Q) : State (pairOut θ P Q) := by
  let e : ((A × B) × (A × B)) ≃ (A × A) × B × B :=
    ⟨fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),fun x => ((x.1.1,x.2.1),x.1.2,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
  exact rec_state h ((p.then_emit q).reindex e)

end Barrier


