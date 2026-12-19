import Barrier.BackwardWord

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


def frame (H K J U R : Op A) (x : ℝ) :=
  travel (-(H-J)) x * (travel H x * U * (travel K x * R)ᴴ) * travel (K-J) x

theorem frame_deriv (H K J U R : Op A) (hk : K.IsHermitian) (hr : R ∈ unitary (Op A))
    (x : ℝ) :
    let L := travel (-(H-J)) x
    let B := travel (K-J) x
    let T := travel H x * U
    let V := travel K x * R
    HasDerivAt (frame H K J U R) (-Complex.I • (L * error T V J * (Vᴴ*B))) x := by
  intro L B T V
  have hv : V ∈ unitary (Op A) := mul_mem (travel_unitary hk _) hr
  have he : error T V J * (Vᴴ * B) = (J*T*Vᴴ - T*Vᴴ*J)*B := by
    have ht : V * (Vᴴ * B) = B := by
      rw [← Matrix.mul_assoc,show V*Vᴴ = 1 from hv.2,Matrix.one_mul]
    simp only [error,Matrix.sub_mul,Matrix.mul_assoc,ht]
  rw [Matrix.mul_assoc L,he]
  convert! ((travel_right (-(H-J)) x).mul
    ((advance H U x).mul (retreat hk R x))).mul (travel_left (K-J) x) using 1
  simp only [L,B,T,V,Pi.mul_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_neg,Matrix.neg_mul,neg_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,smul_neg,smul_sub]
  abel

theorem Cost.absorb (hm : 0 ≤ M) (h : Cost X F M U c)
    (hl : Supported d Xᶜ V) (hr : Supported d Fᶜ W)
    (hv : V ∈ unitary (Alg d)) (hw : W ∈ unitary (Alg d)) :
    Cost X F M (V*U*W) c := by
  have := config_ne d
  intro φ hφ
  exact h _ ((hφ.right hm (CStarRing.norm_of_mem_unitary hw).le hr).left hm
    (CStarRing.norm_of_mem_unitary hv).le hl)

theorem Cost.unframe (hm : 0 ≤ M) (h : Cost X F M (V*(U*Rᴴ)*W) c)
    (hl : Supported d Xᶜ V) (hr : Supported d Fᶜ W) (ht : Supported d Fᶜ R)
    (hv : V ∈ unitary (Alg d)) (hw : W ∈ unitary (Alg d)) (hu : R ∈ unitary (Alg d)) :
    Cost X F M U c := by
  have he := h.absorb hm (support_adj hl) (support_prod (support_adj hr) ht)
    (adj_unitary hv) (mul_mem (adj_unitary hw) hu)
  rw [← Matrix.mul_assoc Vᴴ _ W,← Matrix.mul_assoc Vᴴ V,show Vᴴ*V = 1 from hv.1,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc W,show W*Wᴴ = 1 from hw.2,Matrix.one_mul,
    Matrix.mul_assoc,show Rᴴ*R = 1 from hu.1,Matrix.mul_one] at he
  exact he

end Propagation
end Barrier

