import Barrier.BandRoots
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

def terms (h : Interaction d) (β : ℝ) (I : Finset (Fin h.count)) (i : I) := β • h.term i

def sets (h : Interaction d) (I : Finset (Fin h.count)) (i : I) := h.supp i

theorem terms_eq (h : Interaction d) (β : ℝ) (I : Finset (Fin h.count)) :
    ∑ i, terms h β I i = total h β I := by
  exact Finset.sum_attach I (fun i => β • h.term i)

theorem Front.norm (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (i : I) : ‖terms h μ.β I i‖ ≤ B.J :=
  ((hh.bounds.toBounded.2 i).2).trans a.size

theorem Front.data (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (i : I) :
    (sets h I i).Nonempty ∧ (sets h I i).card ≤ (uniformBounds μ).m₀ ∧ sets h I i ⊆ R ∧
    sets h I i ⊆ Planar.radius periodic loc (a.point i) B.e ∧
      Supported d (sets h I i) (terms h μ.β I i) :=
  ⟨a.live i i.property,(hh.bounds.toBounded.2 i).1,hh.live i,a.radius hh i,
    supported_scale (h.localTerm i) _⟩

theorem Front.roots (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (hi : Contained h I P) :
    CutRoots periodic loc P B.N B.w B.M B.e (uniformBounds μ).m₀ B.J
      (terms h μ.β I) (sets h I) :=
  ⟨a.norm hh,a.point,lines,a.multiplicity hh,a.axes,a.count,
    fun i => ⟨a.live i i.property,(hh.bounds.toBounded.2 i).1,hi i i.property,a.radius hh i,
      supported_scale (h.localTerm i) _⟩⟩

theorem Front.boundary (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (test : Point μ L → Prop) (ht : ∀ i, test (a.point i)) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    B.Boundary periodic loc R test (∑ i : I, f i • terms h μ.β I i) := by
  refine ⟨I,inferInstance,a.point,lines,fun i => f i • terms h μ.β I i,rfl,
    a.multiplicity hh,a.axes,a.count,fun i => ⟨ht i,?_,sets h I i,hh.live i,a.radius hh i,
      (hh.bounds.toBounded.2 i).1,supported_scale (supported_scale (h.localTerm i) _) _⟩⟩
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans (a.norm hh i)

theorem Front.plain (a : Front B periodic loc h I lines) (hh : Physical μ L periodic loc h R)
    (test : Point μ L → Prop) (ht : ∀ i, test (a.point i)) :
    B.Boundary periodic loc R test (total h μ.β I) := by
  simpa only [one_smul,terms_eq] using a.boundary hh test ht (fun _ => 1) (by simp)

end Band
end Barrier.Thermal


