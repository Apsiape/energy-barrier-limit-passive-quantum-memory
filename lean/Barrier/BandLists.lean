import Barrier.TreePhysical
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}

def total (h : Interaction d) (β : ℝ) (I : Finset (Fin h.count)) :=
  ∑ i ∈ I, β • h.term i

theorem total_union (β : ℝ) (hd : Disjoint I D) :
    total h β (I ∪ D) = total h β I + total h β D := Finset.sum_union hd

theorem total_diff (β : ℝ) (hd : D ⊆ I) :
    total h β (I \ D) = total h β I - total h β D := Finset.sum_sdiff_eq_sub hd

theorem total_all (h : Interaction d) (β : ℝ) :
    total h β Finset.univ = β • energy h := by rw [total,energy,Finset.smul_sum]

theorem total_herm (h : Interaction d) (β : ℝ) (I : Finset (Fin h.count)) :
    (total h β I).IsHermitian := by
  change star (∑ i ∈ I, β • h.term i) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [show star (h.term i) = h.term i from (h.herm i).eq]

def Contained (h : Interaction d) (I : Finset (Fin h.count)) (P : Finset S) :=
  ∀ i ∈ I, h.supp i ⊆ P

theorem Contained.mono (hI : Contained h I P) (hi : D ⊆ I) (hp : P ⊆ R) :
    Contained h D R := fun i h' => (hI i (hi h')).trans hp

theorem Contained.support (hI : Contained h I P) (β : ℝ) : Supported d P (total h β I) := by
  apply support_iff_miss.mpr
  intro x hx a b
  show _ * _ = _ * _
  rw [total,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (support_iff_miss.mp (support_mono (supported_scale (h.localTerm i) β)
    (hI i hi)) x hx a b).eq

/-- Coefficients stay in the original slots. Zero terms can lose the
sites outside the component without changing the total. -/
def listOn (h : Interaction d) (P : Finset S) (f : Fin h.count → ℝ)
    (hf : ∀ i, f i ≠ 0 → h.supp i ⊆ P) : Interaction d where
  count := h.count
  supp := fun i => h.supp i ∩ P
  term := fun i => f i • h.term i
  herm := fun i => (h.herm i).smul (show IsSelfAdjoint (f i) by simp [IsSelfAdjoint])
  localTerm := fun i => by
    by_cases hi : f i = 0
    · rw [hi,zero_smul]
      exact zero_support _ _
    rw [Finset.inter_eq_left.mpr (hf i hi)]
    exact supported_scale (h.localTerm i) _

theorem list_physical (hh : Physical μ L periodic loc h R) (hp : P ⊆ R)
    {f : Fin h.count → ℝ} (hf : ∀ i, f i ≠ 0 → h.supp i ⊆ P) (hb : ∀ i, |f i| ≤ 1) :
    Physical μ L periodic loc (listOn h P f hf) P := by
  refine ⟨⟨hh.bounds.1,fun x => ⟨(hh.bounds.2.1 x).1,?_⟩,fun i => ⟨?_,?_⟩⟩,
    fun x hx => hh.dim x (hp hx),fun i => Finset.inter_subset_right⟩
  · apply le_trans _ (hh.bounds.2.1 x).2
    unfold incidence
    change (Finset.univ.filter fun i => x ∈ h.supp i ∩ P).card ≤
      (Finset.univ.filter fun i => x ∈ h.supp i).card
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hi => (Finset.mem_inter.mp hi).1))
  · change ‖f i • h.term i‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans (hh.bounds.2.2 i).1
  intro x hx y hy
  exact (hh.bounds.2.2 i).2 x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1

theorem list_energy (h : Interaction d) (P : Finset S) (f : Fin h.count → ℝ)
    (hf : ∀ i, f i ≠ 0 → h.supp i ⊆ P) (β : ℝ) :
    β • energy (listOn h P f hf) = ∑ i, f i • (β • h.term i) := by
  rw [energy,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end Band
end Barrier.Thermal


