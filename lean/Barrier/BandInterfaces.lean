import Barrier.BandGap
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

def Apart (periodic : Bool) (loc : S → Point μ L) (h : Interaction d)
    (I D : Finset (Fin h.count)) (j : ℝ) :=
  ∀ i ∈ I, ∀ k ∈ D, ∀ x ∈ h.supp i, ∀ y ∈ h.supp k,
    ∃ a, j < (distAxis periodic (loc x a) (loc y a) : ℝ)

theorem Apart.disjoint (hd : Apart periodic loc h I D j)
    (i : I) (k : Fin h.count) (hk : k ∈ D) :
    Disjoint (h.supp k) (region periodic loc (sets h I i) j ∩ R) := by
  apply Finset.disjoint_left.mpr
  intro y hy he
  obtain ⟨x,hx,hxy⟩ := mem_region.mp (Finset.mem_inter.mp he).1
  obtain ⟨a,ha⟩ := hd i i.property k hk x hx y hy
  exact ha.not_ge (hxy a)

theorem Apart.points (hd : Apart periodic loc h I D j)
    (a : Front B periodic loc h I lines) (b : Front B periodic loc h D lines) (i : I) (k : D) :
    Separated periodic (b.point k) (a.point i) j := by
  obtain ⟨u,hu⟩ := hd i i.property k k.property _ (a.mem i) _ (b.mem k)
  refine ⟨u,hu.le.trans_eq ?_⟩
  unfold Front.point
  congr 1
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem interfaces (hh : Physical μ L periodic loc h R) (hx : Disjoint I D)
    (a : Front B periodic loc h (I ∪ D) lines) (hd : Apart periodic loc h I D j) :
    B.Interfaces periodic loc R h (total h μ.β Iᶜ) (total h μ.β (I ∪ D)ᶜ) j
      (a.mono Finset.subset_union_left).point lines (terms h μ.β I) (sets h I) := by
  let ai := a.mono Finset.subset_union_left
  let ad := a.mono Finset.subset_union_right
  refine ⟨hh,ai.norm hh,ai.multiplicity hh,ai.axes,ai.count,ai.data hh,?_⟩
  intro t ht
  have hl (J : Finset (Fin h.count)) : Contained h J R := fun i _ => hh.live i
  have hc : Disjoint (I ∪ D)ᶜ I := disjoint_compl_left.mono_right Finset.subset_union_left
  refine ⟨_,_,list_physical hh (Finset.Subset.refl _) (blend_support (hl Iᶜ) (hl I) t)
      (blend_bound disjoint_compl_left ht),
    list_physical hh (Finset.Subset.refl _) (blend_support (hl (I ∪ D)ᶜ) (hl I) t)
      (blend_bound hc ht),?_,?_,?_,?_,?_,?_⟩
  · rw [terms_eq,blend_energy (hl Iᶜ) (hl I)]
  · rw [terms_eq,blend_energy (hl (I ∪ D)ᶜ) (hl I)]
  · rw [blend_energy (hl Iᶜ) (hl I)]
    exact ai.gap hh (Finset.Subset.refl _) ht
  · rw [blend_energy (hl (I ∪ D)ᶜ) (hl I)]
    exact a.gap hh Finset.subset_union_left ht
  · exact fun i => agree_new (hl Iᶜ) (hl I) (hl (I ∪ D)ᶜ) (hd.disjoint i) _ _
  intro i
  rw [blend_energy (hl Iᶜ) (hl I),blend_energy (hl (I ∪ D)ᶜ) (hl I),total_new h μ.β hx]
  exact ad.plain hh _ (hd.points ai ad i)

end Band
end Barrier.Thermal


