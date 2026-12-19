import Barrier.PlaneConclusion
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

theorem merge_site {x : S} (hx : Supported d {x} A) (hu : A ∈ unitary (Alg d))
    (hV : Product d P V) : Product d (insert x P) (A*V) := by
  induction hV with
  | empty =>
    exact Product.insert (Finset.notMem_empty x) hx hu .empty
  | @insert y Y W U hy hw hW hU ih =>
    by_cases he : x = y
    · subst y
      rw [← Matrix.mul_assoc,Finset.insert_idem]
      exact Product.insert hy (support_prod hx hw) (mul_mem hu hW) hU
    have hxy : Commute A W := commute_outside hx (support_mono hw (by simpa using he))
    rw [← Matrix.mul_assoc,hxy.eq,Matrix.mul_assoc,Finset.insert_comm]
    exact .insert (by simp [hy,Ne.symm he]) hw hW ih

theorem merge (hA : Product d P A) (hB : Product d Q B) : Product d (P ∪ Q) (A*B) := by
  induction hA with
  | empty => simpa
  | insert _ ha hu _ ih =>
    rw [Finset.insert_union, Matrix.mul_assoc]
    exact merge_site ha hu ih

def TestsProduct (φ : Alg d →L[ℂ] ℂ) (c : ℝ) :=
  ∀ P A, Product d P A → ‖φ A‖ ≤ c

/-- Dual formulation of an upper bound on the product norm. -/
def ProductBound (A : Alg d) (u : ℝ) :=
  ∀ (φ : Alg d →L[ℂ] ℂ) (c : ℝ), 0 ≤ c → TestsProduct φ c → ‖φ A‖ ≤ u*c

theorem bound_one (d : Sites S) : ProductBound (1 : Alg d) 1 :=
  fun φ c _ h => by rw [one_mul]; exact h _ _ .empty

theorem bound_local (hp : Small a d P) (ht : Supported d P T) :
    ProductBound T (multiplier a * ‖T‖) :=
  fun φ _ hc hf => product_expansion hp φ.toLinearMap hc (hf _) ht

theorem ProductBound.increase (h : ProductBound A u) (hu : u ≤ v) : ProductBound A v :=
  fun φ c hc hf => (h φ c hc hf).trans (mul_le_mul_of_nonneg_right hu hc)

theorem ProductBound.mul (h : ProductBound A u) (g : ProductBound B v) (hv : 0 ≤ v) :
    ProductBound (A*B) (u*v) := by
  intro φ c hc hf
  rw [mul_assoc]
  apply h (φ.comp ((ContinuousLinearMap.mul ℂ _).flip B)) _ (mul_nonneg hv hc)
  intro P L hl
  exact g (φ.comp (ContinuousLinearMap.mul ℂ _ L)) _ hc
    (fun _ _ hr => hf _ _ (merge hl hr))

theorem ProductBound.sub (h : ProductBound A u) (g : ProductBound B v) :
    ProductBound (A-B) (u+v) := by
  intro φ c hc hf
  rw [map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h φ c hc hf) (g φ c hc hf))

end Barrier.Block


