import Barrier.BandLists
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

def blend (I D : Finset ι) (t : ℝ) (i : ι) :=
  (if i ∈ I then (1:ℝ) else 0) + (if i ∈ D then t else 0)

theorem blend_bound {I D : Finset ι} (hd : Disjoint I D) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : ι) : |blend I D t i| ≤ 1 := by
  by_cases hi : i ∈ I
  · simp [blend,hi,Finset.disjoint_left.mp hd hi]
  by_cases hx : i ∈ D
  · simpa [blend,hi,hx,abs_of_nonneg ht.1] using ht.2
  simp [blend,hi,hx]

theorem blend_support (hi : Contained h I P) (hd : Contained h D P) (t : ℝ)
    (i : Fin h.count) (hx : blend I D t i ≠ 0) : h.supp i ⊆ P := by
  by_cases h₁ : i ∈ I
  · exact hi i h₁
  by_cases h₂ : i ∈ D
  · exact hd i h₂
  simp [blend,h₁,h₂] at hx

theorem blend_energy (hi : Contained h I P) (hd : Contained h D P) (β t : ℝ) :
    β • energy (listOn h P (blend I D t) (blend_support hi hd t)) =
      total h β I + t • total h β D := by
  rw [list_energy,total,total,Finset.smul_sum]
  simp only [blend,add_smul,ite_smul,one_smul,zero_smul,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem blended (hh : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hi : Contained h I P) (hd : Contained h D P) (hx : Disjoint I D) :
    Runs periodic loc P (total h μ.β I) (total h μ.β D) :=
  fun t ht => ⟨_,list_physical hh hp (blend_support hi hd t) (blend_bound hx ht),
    (blend_energy hi hd _ t).symm⟩

theorem sublist (hh : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hi : Contained h I P) :
    ∃ g : Interaction d, Physical μ L periodic loc g P ∧ μ.β • energy g = total h μ.β I := by
  have hd : Contained h ∅ P := by simp [Contained]
  obtain ⟨g,hg,he⟩ := blended hh hp hi hd (by simp) 0 ⟨le_rfl,zero_le_one⟩
  exact ⟨g,hg,by simpa using he.symm⟩

theorem sublist_after (hi : Contained h I Pᶜ) (hd : Contained h D P) (hx : Disjoint I D)
    (β : ℝ) : AfterCut (total h β (I ∪ D)) P :=
  ⟨_,_,total_herm h β I,hi.support β,hd.support β,total_union β hx⟩

theorem agree_blend (hi : Contained h I P) (hd : Contained h D P)
    (hf : Contained h F P) (hg : Contained h G P)
    (he : ∀ i, ¬Disjoint (h.supp i) U → (i ∈ I ↔ i ∈ F) ∧ (i ∈ D ↔ i ∈ G)) (β t : ℝ) :
    agree (listOn h P (blend I D t) (blend_support hi hd t))
      (listOn h P (blend F G t) (blend_support hf hg t)) β U := by
  rw [agree,energy,energy,distant,distant,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change Fin h.count at i
  by_cases hx : Disjoint (h.supp i) U
  · have hh : Disjoint (h.supp i ∩ P) U := hx.mono_left Finset.inter_subset_left
    simp [listOn,hh]
  obtain ⟨h₁,h₂⟩ := he i hx
  simp only [listOn,blend,h₁,h₂]
  all_goals split_ifs <;> rfl

end Band
end Barrier.Thermal


