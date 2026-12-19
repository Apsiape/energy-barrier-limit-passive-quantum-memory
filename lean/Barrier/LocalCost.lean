import Barrier.ProductCost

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


def leftAction (P U : Alg d) : Alg d →ₗ[ℂ] Alg d :=
  ((LinearMap.mul ℂ _).flip U).comp (LinearMap.mul ℂ _ P)

def errorAction (P U R : Alg d) : Alg d →ₗ[ℂ] Alg d where
  toFun V := P * error U R V
  map_add' V W := by
    simp only [error,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub]
    abel
  map_smul' z V := by
    simp only [error,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,smul_sub,RingHom.id_apply]

theorem Base.localOp (hb : Base X F H K M τ b C) (hc : 0 ≤ C)
    (hu : Word F H K t U R)
    (hp : Word F H K p P T) (ht : p+t ≤ τ) (hy : Small a d Y) (hv : Supported d Y V) :
    Cost X F M (P*V*U) (multiplier a * ‖V‖ * (C*Real.exp (b*(p+t)))) := by
  intro φ hφ
  exact product_expansion hy (φ.toLinearMap.comp (leftAction P U)) (by positivity)
    (fun _ h' => Base.product hb hu hp ht h' φ hφ) hv

theorem Signal.localOp {f : ℝ → ℝ} (hh : Signal X F H K M τ b w f)
    (g : Generators F H K) (hm : 0 ≤ M) (hw : ∀ x, 0 < w x) (hf : 0 ≤ f t)
    (hu : Word F H K t U R)
    (hp : Word F H K p P T) (ht : p+t ≤ τ) (hy : Y ⊆ Fᶜ)
    (hs : Small a d Y) (hv : Supported d Y V) :
    Cost X F M (P*error U R V)
      (multiplier a * ‖V‖ * (f t * Real.exp (b*(p+t)) * ∑ x ∈ Y, w x)) := by
  intro φ hφ
  have hn : 0 ≤ ∑ x ∈ Y, w x := Finset.sum_nonneg fun x _ => (hw x).le
  exact product_expansion hs (φ.toLinearMap.comp (errorAction P U R)) (by positivity)
    (fun _ h' => Signal.product hh g hm hu hp ht hy h' φ hφ) hv

end Propagation
end Barrier

