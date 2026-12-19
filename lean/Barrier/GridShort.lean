import Barrier.GridSlab
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

theorem slab_layout (μ : Micro) (hh : L ≤ h) (hw : 0 < w) (hn : 0 < n)
    (hu : L/n+1 ≤ 200*w ∨ L ≤ 200*w)
    (he : (100*w ≤ L/n ∧ n%2 = 0) ∨ n = 1) :
    Nonempty (Layout μ L h w) := by
  refine ⟨⟨slabs μ L n,fun hv hne => slab_shape hh hu hv hne,?_,?_,?_⟩⟩
  · rintro c b V U p ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ hp hq
    have hij : i = j := unique (x := p (axis μ)) hp hq
    rw [hij]
    exact ⟨rfl,rfl⟩
  · rintro c V U p q ⟨i,rfl,rfl⟩ ⟨j,hij,rfl⟩ hp hq hc
    have h' : i = j := by
      rcases he with ⟨hl,he⟩|rfl
      · exact slab_sep hw hl he hij hp hq (hc (axis μ))
      · exact Subsingleton.elim _ _
    rw [h']
  · have hcov (p : Point μ L) : ∃ c V, V ∈ slabs μ L n c ∧ p ∈ V := by
      obtain ⟨i,hi⟩ := locate hn (p (axis μ))
      exact ⟨_,_,⟨i,rfl,rfl⟩,hi⟩
    simp [no_reserve hcov]

/-- For short samples the whole lattice is itself an admissible slab. -/
theorem short (μ : Micro) (hh : L ≤ h) (hw : 0 < w) : Nonempty (Layout μ L h w) := by
  by_cases hl : L ≤ 200*w
  · exact slab_layout μ hh hw (n := 1) Nat.zero_lt_one (.inr hl) (.inr rfl)
  obtain ⟨hn,hm,_,hu⟩ := quotient (by omega : 0 < 200*w) (le_of_not_ge hl)
  let n := L / (200*w)
  have hp : 0 < 2*n := by omega
  have hb : 100*w ≤ L/(2*n) := by
    rw [Nat.le_div_iff_mul_le hp,show 100*w*(2*n) = n*(200*w) by ring]
    exact hm
  have ht : L/(2*n)+1 ≤ 200*w := by
    have ht : L / (2*n) = L/n/2 := by rw [Nat.div_div_eq_div_mul,mul_comm n]
    change L/n+1 ≤ _ at hu
    omega
  exact slab_layout μ hh hw hp (.inl ht) (.inl ⟨hb,by omega⟩)

end Barrier.Grid


