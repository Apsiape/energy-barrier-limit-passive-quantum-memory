import Barrier.PlanarCodes

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

variable {τ : Type} [Fintype τ]
variable {M : ℕ} {root : τ → Point μ L}


def Multiplicity (root : τ → Point μ L) (M : ℕ) :=
  ∀ z : Point μ L, (Finset.univ.filter fun i => root i = z).card ≤ M

def OnAxes (root : τ → Point μ L) (lines : Finset (Bool × Fin L)) :=
  ∀ i, ∃ u ∈ lines, root i (fixed μ u.1) = u.2

theorem fiber_bound (hm : Multiplicity root M)
    (U : Finset τ) (h : ∀ i ∈ U, ∀ j ∈ U, root i = root j) : U.card ≤ M := by
  rcases U.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  refine le_trans (Finset.card_le_card ?_) (hm (root i))
  exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj i hi⟩

/-- On a fixed horizontal or vertical line, each projected bin contains at
most 26 points before multiplicity, uniformly in the length of the line. -/
theorem axis_count (hD : μ.D = 2) (hm : Multiplicity root M)
    (periodic steep : Bool) (z : Point μ L) (axis : Bool) (c : Fin L) (n : ℕ) :
    (Finset.univ.filter fun i => root i (fixed μ axis) = c ∧
      profile periodic root z steep i = n).card ≤ 26*M := by
  let V (u : Code) := Finset.univ.filter fun i =>
    root i (fixed μ axis) = c ∧ diag steep (root i) z = value L n u
  have hv (u : Code) : (V u).card ≤ M := by
    refine fiber_bound hm _ fun i hi j hj => ?_
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    exact diag_unique hD steep axis (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm)
  apply le_trans (b := (Finset.univ.biUnion V).card)
  · refine Finset.card_le_card fun i hi => ?_
    obtain ⟨hc,hn⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨u,hu⟩ := code_exists periodic L (diag_abs steep (root i) z) (Fin.pos c)
    unfold profile at hn
    rw [hn] at hu
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hc,hu⟩⟩
  apply (Finset.card_biUnion_le_card_mul _ _ M (fun u _ => hv u)).trans
  norm_num [Code]

theorem axes_count (hD : μ.D = 2) (hm : Multiplicity root M)
    {lines : Finset (Bool × Fin L)} (hl : OnAxes root lines)
    (periodic steep : Bool) (z : Point μ L) (n : ℕ) :
    (Finset.univ.filter fun i => profile periodic root z steep i = n).card ≤
      lines.card * (26*M) := by
  let V (u : Bool × Fin L) := Finset.univ.filter fun i =>
    root i (fixed μ u.1) = u.2 ∧ profile periodic root z steep i = n
  refine le_trans ?_ (Finset.card_biUnion_le_card_mul lines V (26*M)
    (fun u _ => axis_count hD hm periodic steep z u.1 u.2 n))
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨u,hu,hx⟩ := hl i
  exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hx,(Finset.mem_filter.mp hi).2⟩⟩

end Barrier.Planar

