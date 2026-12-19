import Barrier.BandBoundary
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

theorem total_compl (h : Interaction d) (β : ℝ) (I : Finset (Fin h.count)) :
    total h β Iᶜ = β • energy h - total h β I := by
  have he := total_union (h := h) β (disjoint_compl_left (a := I))
  rw [Finset.union_comm,Finset.union_compl,total_all] at he
  exact eq_sub_of_add_eq he.symm

theorem Front.gap (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (hD : D ⊆ I) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    B.Boundary periodic loc R (fun _ => True)
      (μ.β • energy h - (total h μ.β Iᶜ + t • total h μ.β D)) := by
  let f (i : I) := 1 - if i.val ∈ D then t else 0
  have hf (i) : |f i| ≤ 1 := by
    unfold f
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact sub_le_self _ ht.1
    simp
  have he : μ.β • energy h - (total h μ.β Iᶜ + t • total h μ.β D) =
      ∑ i : I, f i • terms h μ.β I i := by
    rw [total_compl,show μ.β • energy h - (μ.β • energy h - total h μ.β I +
      t • total h μ.β D) = total h μ.β I - t • total h μ.β D by abel]
    change _ = ∑ i ∈ I.attach, (1 - if i.val ∈ D then t else 0) • (μ.β • h.term i)
    rw [Finset.sum_attach I (fun i => (1 - if i ∈ D then t else 0) • (μ.β • h.term i))]
    simp only [sub_smul,one_smul,ite_smul,zero_smul,Finset.sum_sub_distrib,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hD,
      total,Finset.smul_sum]
  rw [he]
  exact a.boundary hh _ (fun _ => trivial) f hf

theorem total_new (h : Interaction d) {I D : Finset (Fin h.count)} (β : ℝ) (hx : Disjoint I D) (t : ℝ) :
    total h β Iᶜ + t • total h β I - (total h β (I ∪ D)ᶜ + t • total h β I) =
      total h β D := by
  rw [total_compl,total_compl,total_union β hx]
  abel

theorem agree_new (hi : Contained h Iᶜ R) (hd : Contained h I R)
    (hg : Contained h (I ∪ D)ᶜ R) (hu : ∀ i ∈ D, Disjoint (h.supp i) U) (β t : ℝ) :
    agree (listOn h R (blend (I ∪ D)ᶜ I t) (blend_support hg hd t))
      (listOn h R (blend Iᶜ I t) (blend_support hi hd t)) β U := by
  refine agree_blend hg hd hi hd ?_ β t
  intro i he
  have hn : i ∉ D := fun hx => he (hu i hx)
  simp [hn]

end Band
end Barrier.Thermal


