import Barrier.GridFamily
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

variable {a d : Fin μ.D → Fin n} {s t : ℕ} {k l : Fin μ.D}

def skin (L w : ℕ) (i : Fin n) :=
  Finset.univ.filter fun x : Fin L => cell i x ∧ ¬ middle w i x

def bands (L n w : ℕ) := Finset.univ.biUnion fun i : Fin n => skin L w i

theorem skin_bound (L w : ℕ) (i : Fin n) : (skin L w i).card ≤ 300*w := by
  let f (x : Fin L) := if x.val < lo L i + 200*w then x.val - lo L i
    else 200*w + (hi L i - 1 - x.val)
  have hf : ∀ x ∈ skin L w i, f x ∈ Finset.range (300*w) := by
    intro x hx
    obtain ⟨_,⟨ha,hb⟩,hc⟩ := Finset.mem_filter.mp hx
    unfold middle at hc
    rw [Finset.mem_range]
    unfold f
    split <;> omega
  have hi : Set.InjOn f (skin L w i) := by
    intro x hx y hy he
    obtain ⟨_,⟨ha,hb⟩,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,⟨hc,hd⟩,_⟩ := Finset.mem_filter.mp hy
    unfold f at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  exact (Finset.card_le_card_of_injOn f hf hi).trans_eq (Finset.card_range _)

theorem bands_bound (L n w : ℕ) : (bands L n w).card ≤ n*(300*w) := by
  unfold bands
  refine (Finset.card_biUnion_le_card_mul _ _ (300*w) (fun i _ => skin_bound _ _ i)).trans ?_
  simp

theorem reserve_pair (hn : 0 < n) (hw : 0 < w)
    (hp : p ∈ remainder (pieces μ L n w)) :
    ∃ k l, k ≠ l ∧ p k ∈ bands L n w ∧ p l ∈ bands L n w := by
  choose a ha using fun k => locate hn (p k)
  have hm : ∃ k, mark w (a k) (p k) := by
    by_contra! h
    have hr : p ∈ room w 0 a := by
      intro k
      have hl := not_lt.mp (fun hk => h k ⟨ha k,hk⟩)
      simpa using And.intro hl (ha k).2
    obtain ⟨s,hs⟩ := shell_cover hw hr
    exact hp ⟨_,_,Member.layer a s,hs⟩
  obtain ⟨k,hk⟩ := hm
  have hd : ¬ ∀ l, l ≠ k → middle w (a l) (p l) :=
    fun h => hp ⟨_,_,Member.panelFace a k,hk,h⟩
  push Not at hd
  obtain ⟨l,hl,hg⟩ := hd
  refine ⟨k,l,hl.symm,Finset.mem_biUnion.mpr ⟨a k,Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha k,?_⟩⟩,Finset.mem_biUnion.mpr
      ⟨a l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha l,hg⟩⟩⟩
  have hh := hk.2
  unfold middle
  omega

end Barrier.Grid


