import Barrier.AttachCut

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]

variable {p s β v : ℝ} {m : ℕ}

open Propagation
variable {X Y : Finset S} {u : ℝ}


def swapSplit (A : Type) [Fintype A] [Nonempty A] (d : Sites S) :
    Config d × A ≃ Config (sites A d) := (Equiv.prodComm _ _).trans (split A d).symm

theorem lift_right (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (d : Sites S) (K : Alg d) :
    QIT.reindexHom (swapSplit A d) (liftOp A d K) = K ⊗ₖ (1 : Op A) := by
  ext i j
  change ((1 : Op A) ⊗ₖ K) (split A d (swapSplit A d i)) (split A d (swapSplit A d j)) = _
  simp [swapSplit,mul_comm]
  exact Or.inl rfl

theorem right_out {Z : Alg (sites A d)} (hz : Supported (sites A d) (here Finset.univ)ᶜ Z) :
    ∃ T : Op A, QIT.reindexHom (swapSplit A d) Z = (1 : Alg d) ⊗ₖ T := by
  obtain ⟨U,rfl⟩ := hz
  let e := swapSplit A d
  let a := defaultPiece d Finset.univ
  let i₀ : Config d := fun x => a ⟨x,Finset.mem_univ x⟩
  let f := fun z : A => restrictCfg (here Finset.univ)ᶜ (e (i₀,z))
  have hf (i : Config d × A) : restrictCfg (here Finset.univ)ᶜ (e i) = f i.2 := by
    funext x
    rcases x with ⟨_|x,hx⟩
    · rfl
    simp at hx
  refine ⟨U.submatrix f f,?_⟩
  ext i j
  have he : (∀ x ∉ (here Finset.univ)ᶜ, e i x = e j x) ↔ i.1 = j.1 := by
    constructor
    · intro h
      funext x
      exact h (some x) (by simp)
    rintro h (_|x) hx
    · simp at hx
    exact congrFun h x
  change (if ∀ x ∉ (here Finset.univ)ᶜ, e i x = e j x then
    U (restrictCfg _ (e i)) (restrictCfg _ (e j)) else 0) =
    (1 : Alg d) i.1 j.1 * U (f i.2) (f j.2)
  rw [hf,hf,Matrix.one_apply]
  simp only [he,ite_mul,one_mul,zero_mul]

theorem attached_product (K : Alg d) (hk : K.IsHermitian)
    {ρ : Op (A × Config d)} (hρ : State ρ) (hm : 0 < m) :
    let p : ℝ := 2*m
    ∃ σ : Op A, State σ ∧ traceNorm (ρ - σ ⊗ₖ gibbs 1 K) ≤
      2*p*distance p K Finset.univ (target p ((1 : Op A) ⊗ₖ K) ρ) := by
  intro p
  have hρ' : State (QIT.reindexHom (split A d) ρ) := hρ.relabel _
  obtain ⟨σ,hσ,ht⟩ := reference_comparison (swapSplit A d) hk (lift_right A d K)
    (fun _ hz => right_out hz) hρ' hm
  have he : (QIT.reindexHom (split A d) ρ).submatrix (swapSplit A d) (swapSplit A d) =
      ρ.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext i j
    change ρ (split A d (swapSplit A d i)) (split A d (swapSplit A d j)) = _
    simp [swapSplit]
  have hg : gibbs 1 K ⊗ₖ σ = (σ ⊗ₖ gibbs 1 K).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by ext; simp [mul_comm]
  rw [he,hg,relabel_trace] at ht
  refine ⟨σ,hσ,?_⟩
  rw [distance,← target_relabel _ hρ]
  exact ht

end Ancilla
end Barrier

