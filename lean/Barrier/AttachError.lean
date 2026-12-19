import Barrier.TailEstimate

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


theorem physical_far (Y : Finset S) :
    (here Y)ᶜ ∩ here Finset.univ = here Yᶜ := by
  ext x
  cases x <;> simp

theorem here_in (hx : X ⊆ Y) : Disjoint (here X) (here Y)ᶜ :=
  Finset.disjoint_left.mpr fun _ h hx' => Finset.mem_compl.mp hx' (here_mono hx h)

theorem far_in (Y : Finset S) : (here Y)ᶜᶜ ⊆ here Finset.univ := by
  rw [compl_compl]
  exact here_mono (Finset.subset_univ _)

theorem far_from (a : Point μ L)
    (hd : ∀ x ∈ X, x ∉ region periodic loc Yᶜ u) :
    ∀ x ∈ here X, x ∉ region periodic (place loc a) ((here Y)ᶜ ∩ here Finset.univ) u := by
  rw [physical_far]
  rintro (_|x) hx hx'
  · exact none_out hx
  have he := Finset.mem_inter.mpr ⟨hx',mem_here.mpr (Finset.mem_univ x)⟩
  rw [region_here] at he
  exact hd x (mem_here.mp hx) (mem_here.mp he)

theorem cost_here (periodic : Bool) (loc : S → Point μ L) (a : Point μ L)
    (P Y : Finset S) (s : ℝ) (m : ℕ) :
    physicalCost periodic (place loc a) (here Finset.univ) (here P) (here Y) s m =
      comparisonCost (μ := budget μ) periodic loc P Y s m := by
  simp only [physicalCost,comparisonCost,region_here,potentialCost,errorScale,avgCost,regionSize,
    card_here]
  rfl

def inputError (periodic : Bool) (loc : S → Point μ L) (P Y : Finset S) (s : ℝ)
    (m : ℕ) (h : Interaction d) (ρ : Op (A × Config d)) :=
  let p : ℝ := 2*m
  let K := μ.β • energy h
  (4*p*distance p K P (target p ((1 : Op A) ⊗ₖ K) ρ) +
    comparisonCost (μ := budget μ) periodic loc P Y s m)/2

theorem error_here (periodic : Bool) (loc : S → Point μ L) (a : Point μ L)
    (P Y : Finset S) (s : ℝ) (m : ℕ) (h : Interaction d)
    {ρ : Op (A × Config d)} (hρ : State ρ) :
    patchError periodic (place loc a) (here Finset.univ) (here P) (here Y)ᶜ s m (terms A h)
      (QIT.reindexHom (split A d) ρ) = inputError periodic loc P Y s m h ρ := by
  have he : (budget μ).β • energy (terms A h) =
      QIT.reindexHom (split A d) ((1 : Op A) ⊗ₖ (μ.β • energy h)) := by
    rw [terms_energy,← lift_real]
    rfl
  simp only [patchError,inputError,compl_compl,cost_here,he,target_relabel _ hρ]
  rfl

end Ancilla
end Barrier

