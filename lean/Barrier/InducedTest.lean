import Barrier.InducedSign
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Induced
open Broad
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example Thermal.Band
variable {Z : Alg d} {F : Finset S}
variable {μ : Micro} {n : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

open Nested

theorem cost_lift (hm : 1 < m) {X : Alg (sites d F)} (hx : X.PosDef)
    (h : Interaction d) (F₀ : ℝ) :
    let G := boltz (1/(2*m)) (centered h F₀ F)
    sn m (G * (up d F X)⁻¹ * G) =
      sn m (1:Op (Piece d Fᶜ)) * cost (centered (terms h F) F₀ Finset.univ) X m := by
  dsimp only
  rw [← lift_weight,up_inv hx.isUnit,← map_mul,← map_mul,up_sn hm,cost,
    test_inverse (centered_herm _ _ _) hx]

theorem lift_test (hm : 1 < (k:ℝ)) (hp : P ⊆ F) (h : Interaction d) (β : ℝ)
    (ht : ∀ X : Alg (sites d F), X.PosDef →
      let H := centered (terms h F) β Finset.univ
      ∃ (I : Type) (_ : Fintype I) (K : I → Alg (sites d F)),
        Discards (part F P) (part F Q) K ∧
        cost H (Block.dual K X) k ≤ a * cost H X k) :
    TestBound P Q F (boltz (1/(2*k)) (centered h β F)) k a := by
  intro Z hz hs
  obtain ⟨I,hI,K,hk,he⟩ := ht (down F Z) (down_pd F hz)
  refine ⟨I,hI,_,lift_channel hp hk,?_⟩
  rw [← up_down hs,up_dual,cost_lift hm (dual_pd hk (down_pd F hz)),cost_lift hm (down_pd F hz),
    mul_left_comm a]
  exact mul_le_mul_of_nonneg_left he (Schatten.nonneg _ _)

theorem part_below (hf : F ⊆ R) (ℓ : S → ℕ) (w : ℕ) :
    below Finset.univ (fun x : ↥F => ℓ x.val) w = part F (below R ℓ w) := by
  ext x
  simp only [mem_below,Finset.mem_univ,true_and,mem_part,hf x.property]

end Barrier.Induced


