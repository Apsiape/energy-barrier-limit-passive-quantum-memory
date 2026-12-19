import Barrier.WideCount
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


def loadPair (μ : Micro) (n r s : ℕ) := r*s*(4*(n+1))^(μ.D-2)*μ.occupancy

theorem pair_count (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a n)
    (hne : i ≠ j) (X Y : Finset (Fin L)) (hx : X.card ≤ r) (hy : Y.card ≤ s)
    (he : ∀ x ∈ P, loc x i ∈ X ∧ loc x j ∈ Y) :
    P.card ≤ loadPair μ n r s := by
  let V (k : Fin μ.D) := if k = i then X else if k = j then Y else coordBall periodic (a k) n
  have ht (x : S) (h : x ∈ P) (k : Fin μ.D) : loc x k ∈ V k := by
    unfold V
    split
    · next e => rw [e]; exact (he x h).1
    split
    · next e => rw [e]; exact (he x h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb x h k⟩
  let T := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hc : T.card = μ.D-2 := by
    unfold T
    rw [Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have hv : ∏ k ∈ T, (V k).card ≤ (4*(n+1))^(μ.D-2) := by
    rw [← hc,← Finset.prod_const]
    apply Finset.prod_le_prod
    intro k hk
    obtain ⟨hj,hk⟩ := Finset.mem_erase.mp hk
    unfold V
    rw [ite_eq_right (Finset.mem_erase.mp hk).1,ite_eq_right hj]
    exact coordBall_card _ _ _
  apply (grid hh V ht).trans
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ hj,
    ← mul_assoc,loadPair]
  have hi : (V i).card ≤ r := by simpa [V] using hx
  have hj' : (V j).card ≤ s := by simpa [V,hne.symm] using hy
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hi hj') hv)

end Barrier.Wide


