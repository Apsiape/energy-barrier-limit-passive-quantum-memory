import Barrier.LocalCost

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


def hits (h : Interaction d) (x : S) :=
  Finset.univ.filter fun i => x ∈ h.supp i

theorem comm_sum {O G : Alg d} {x : S} (hx : x ∉ F)
    (ho : Supported d {x} O) (hg : Supported d F G) (h : Interaction d) (β : ℝ) :
    bracket O (β • energy h + G) = ∑ i ∈ hits h x, bracket O (β • h.term i) := by
  have he : Commute O G := (commute_outside hg (support_mono ho (by simpa using hx))).symm
  have hf : bracket O (β • energy h + G) = ∑ i, bracket O (β • h.term i) := by
    simp only [energy,Finset.smul_sum,bracket,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,
      Matrix.sum_mul,he.eq,Finset.sum_sub_distrib]
    abel
  rw [hf]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  have hn : x ∉ h.supp i := fun e => hnot (Finset.mem_filter.mpr ⟨hi,e⟩)
  have hc := (commute_outside (H := h.term i) (h.localTerm i)
    (support_mono ho (by simpa using hn))).symm
  rw [bracket,(hc.smul_right β).eq,sub_self]

def contribution (F : Finset S) (h : Interaction d) (β : ℝ)
    (U R O : Alg d) (i : Fin h.count) :=
  if h.supp i ⊆ Fᶜ then error U R (bracket O (β • h.term i))
  else bracket O (β • h.term i)*U

theorem source_split {O G : Alg d} {x : S} (hx : x ∉ F)
    (ho : Supported d {x} O) (hg : Supported d F G) (h : Interaction d) (β : ℝ)
    (U R : Alg d) :
    source (β • energy h + G) (inside h β Fᶜ) U R O =
      ∑ i ∈ hits h x, contribution F h β U R O i := by
  have hz : Supported d F (0 : Alg d) :=
    support_iff_miss.mpr fun _ _ _ _ => Commute.zero_left _
  have he := comm_sum hx ho hz (internal h Fᶜ) β
  rw [add_zero] at he
  change bracket O (inside h β Fᶜ) =
    ∑ i ∈ hits h x, bracket O (β • (if h.supp i ⊆ Fᶜ then h.term i else 0)) at he
  rw [source,show ∀ A B, bracket O (A-B) = bracket O A - bracket O B by
    intro A B; simp only [bracket,Matrix.mul_sub,Matrix.sub_mul]; abel,
    comm_sum hx ho hg,he]
  simp only [error,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold contribution
  split <;> simp [error,bracket]

end Propagation
end Barrier

