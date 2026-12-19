import Barrier.TripleConfig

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

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


theorem lift_left (hx : Disjoint X F) (hu : Supported d Xᶜ U) :
    ∃ A : Op (Piece d F × Piece d (F ∪ X)ᶜ), ‖A‖ ≤ ‖U‖ ∧
      QIT.reindexHom (siteGrouping d hx) U = onAS (Piece d X) A := by
  let e := siteGrouping d hx
  let f (i : Piece d F × Piece d (F ∪ X)ᶜ) := e (i.1,i.2,defaultPiece d X)
  have hf : Function.Injective f := by
    intro i j hij
    have hh := e.injective hij
    exact congrArg (fun k : Triple d F X => (k.1,k.2.1)) hh
  have he (i : Triple d F X) :
      restrictCfg Xᶜ (e i) = restrictCfg Xᶜ (f (i.1,i.2.1)) := by
    funext x
    simp [restrictCfg,f,e,siteGrouping,assemble,Finset.mem_compl.mp x.property]
  refine ⟨_,restrict_norm U hf,?_⟩
  ext i j
  change U (e i) (e j) = U (f (i.1,i.2.1)) (f (j.1,j.2.1)) *
    (1 : Op (Piece d X)) i.2.2 j.2.2
  obtain ⟨A,rfl⟩ := hu
  have h₁ := agree_right d hx i j
  have h₂ : ∀ x ∉ Xᶜ, f (i.1,i.2.1) x = f (j.1,j.2.1) x :=
    (agree_right d hx _ _).mpr rfl
  change (if ∀ x ∉ Xᶜ, e i x = e j x then A (restrictCfg Xᶜ (e i))
      (restrictCfg Xᶜ (e j)) else 0) =
    (if ∀ x ∉ Xᶜ, f (i.1,i.2.1) x = f (j.1,j.2.1) x then
      A (restrictCfg Xᶜ (f (i.1,i.2.1))) (restrictCfg Xᶜ (f (j.1,j.2.1))) else 0) *
        (1 : Op (Piece d X)) i.2.2 j.2.2
  rw [ite_eq_left h₂,he i,he j,Matrix.one_apply]
  simp only [e,h₁,mul_ite,mul_zero,mul_one]

theorem lift_right (hx : Disjoint X F) (hu : Supported d Fᶜ U) :
    ∃ B : Op (Piece d (F ∪ X)ᶜ × Piece d X), ‖B‖ ≤ ‖U‖ ∧
      QIT.reindexHom (siteGrouping d hx) U = onSB (Piece d F) B := by
  let e := siteGrouping d hx
  let f (i : Piece d (F ∪ X)ᶜ × Piece d X) := e (defaultPiece d F,i)
  have hf : Function.Injective f := fun _ _ hij => congrArg Prod.snd (e.injective hij)
  have he (i : Triple d F X) :
      restrictCfg Fᶜ (e i) = restrictCfg Fᶜ (f i.2) := by
    funext x
    simp [restrictCfg,f,e,siteGrouping,assemble,Finset.mem_compl.mp x.property]
  refine ⟨_,restrict_norm U hf,?_⟩
  ext i j
  change U (e i) (e j) = (1 : Op (Piece d F)) i.1 j.1 * U (f i.2) (f j.2)
  obtain ⟨A,rfl⟩ := hu
  have h₁ := agree_left d hx i j
  have h₂ : ∀ x ∉ Fᶜ, f i.2 x = f j.2 x := (agree_left d hx _ _).mpr rfl
  change (if ∀ x ∉ Fᶜ, e i x = e j x then A (restrictCfg Fᶜ (e i))
      (restrictCfg Fᶜ (e j)) else 0) =
    (1 : Op (Piece d F)) i.1 j.1 * (if ∀ x ∉ Fᶜ, f i.2 x = f j.2 x then
      A (restrictCfg Fᶜ (f i.2)) (restrictCfg Fᶜ (f j.2)) else 0)
  rw [ite_eq_left h₂,he i,he j,Matrix.one_apply]
  simp only [e,h₁,ite_mul,zero_mul,one_mul]

end Propagation
end Barrier

