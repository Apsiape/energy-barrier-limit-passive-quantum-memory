import Barrier.MeanOrders
import Barrier.Direct

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


namespace DoubleCut
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

theorem doubled_pure {V : Matrix A B ℂ} (h : overlap V V = 1) : Pure (doubled V) := by
  have hp := posSemidef_conjTranspose_mul_self V
  have ht : trace (Vᴴ * V) = 1 := Complex.ext h
    (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,_,rfl⟩
  rw [← QIT.trace_ptrR (doubled V)]
  change trace (dropR (doubled V)) = 1
  rw [doubled_live,trace_mul_comm,ht]

theorem transpose_state {ρ : Op A} (h : State ρ) : State ρᵀ :=
  ⟨h.1.transpose,(trace_transpose _).trans h.2⟩

theorem entropy_transpose {ρ : Op A} (h : State ρ) : H ρᵀ = H ρ := by
  rw [H_charpoly (transpose_state h),H_charpoly h,charpoly_transpose]

def reshape (X : Op (A × S × B)) : Matrix (S × A × A) (S × B × B) ℂ :=
  Matrix.of fun i j => X (i.2.1,i.1,j.2.1) (i.2.2,j.1,j.2.2)

/-- Marginal on the live middle and the two copies of the left side. -/
def arm (X : Op (A × S × B)) := reshape X * (reshape X)ᴴ

theorem reshape_norm (X : Op (A × S × B)) : overlap (reshape X) (reshape X) = hsSq X := by
  let e : (S × B × B) × S × A × A ≃ (A × S × B) × A × S × B :=
    ⟨fun ⟨⟨t,b,q⟩,s,a,p⟩ => ((p,t,q),a,s,b),
     fun ⟨⟨p,t,q⟩,a,s,b⟩ => ((t,b,q),s,a,p),fun _ => rfl, fun _ => rfl⟩
  rw [overlap,hsSq]
  congr 1
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {X Y : Op (A × S × B)}

theorem arm_state (h : hsSq X = 1) : State (arm X) := by
  have hh := (doubled_pure ((reshape_norm X).trans h)).1.left
  rwa [doubled_live] at hh

theorem arm_variation (hx : hsSq X = 1) (hy : hsSq Y = 1) :
    variation (arm X) (arm Y) ≤ hs (X-Y) := by
  have he : reshape X - reshape Y = reshape (X-Y) := by ext; rfl
  apply (variation_gram (arm_state hx) (arm_state hy)
    (X := reshape X) (Y := reshape Y) rfl rfl).trans_eq
  rw [he,reshape_norm]
  rfl

theorem adj_norm (X : Op A) : hsSq Xᴴ = hsSq X := by
  rw [hsSq,hsSq,conjTranspose_conjTranspose,trace_mul_comm]

end DoubleCut
end Barrier

