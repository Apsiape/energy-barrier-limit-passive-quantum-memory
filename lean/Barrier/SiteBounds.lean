import Barrier.LocalRatio

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


variable {m : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point m L}
  {d : Sites S} {h : Interaction d}

/-- A finite list of coordinate candidates in both the open and periodic cases. -/
abbrev Offsets (r : ℕ) := Bool × Bool × Fin (r+1)

def candidate (x : Fin L) {r : ℕ} (a : Offsets r) : ℕ :=
  if a.1 then (if a.2.1 then x.val + a.2.2.val else x.val - a.2.2.val)
  else if a.2.1 then x.val + a.2.2.val - L else x.val + L - a.2.2.val

theorem axis_candidate {x y : Fin L} {r : ℕ} (hd : distAxis periodic x y ≤ r) :
    ∃ a : Offsets r, candidate x a = y.val := by
  let n := x.val - y.val + (y.val - x.val)
  by_cases hn : n ≤ r
  · let k : Fin (r+1) := ⟨n,by omega⟩
    by_cases hx : x.val ≤ y.val
    · exact ⟨(true,true,k),by simp [candidate,k,n]; omega⟩
    · exact ⟨(true,false,k),by simp [candidate,k,n]; omega⟩
  · have ht : L-n ≤ r := by
      change (if periodic then min n (L-n) else n) ≤ r at hd
      split at hd <;> omega
    let k : Fin (r+1) := ⟨L-n,by omega⟩
    by_cases hx : x.val ≤ y.val
    · exact ⟨(false,false,k),by simp [candidate,k,n]; omega⟩
    · exact ⟨(false,true,k),by simp [candidate,k,n]; omega⟩

def siteVolume (m : Micro) (r : ℕ) : ℕ := (4*(r+1))^m.D * m.occupancy

theorem site_count (hl : LocalBounds m L periodic loc h)
    (U : Finset S) (a : Point m L) {r : ℕ}
    (hu : ∀ x ∈ U, ∀ j, distAxis periodic (a j) (loc x j) ≤ r) :
    U.card ≤ siteVolume m r := by
  let b (c : Fin m.D → Offsets r) (j : Fin m.D) :=
    if hh : candidate (a j) (c j) < L then (⟨candidate (a j) (c j),hh⟩ : Fin L) else a j
  let V (c : Fin m.D → Offsets r) := Finset.univ.filter fun i => loc i = b c
  have hs : U ⊆ Finset.univ.biUnion V := by
    intro x hx
    choose c hc using fun j => axis_candidate (hu x hx j)
    refine Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    funext j
    exact Fin.ext (by simp [b,hc,(loc x j).isLt])
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_biUnion_le_card_mul _ _ m.occupancy (fun i _ => hl.1 (b i))).trans
  simp [siteVolume,Offsets,← mul_assoc]

def uniformBounds (m : Micro) : Bounds where
  d₀ := m.dim
  m₀ := max 1 (siteVolume m ⌊m.r⌋₊)
  I₀ := max 1 m.z
  J₀ := max 1 (m.β*m.J)
  hm := le_max_left _ _
  hI := le_max_left _ _
  hJ := le_max_left _ _

theorem LocalBounds.toBounded (hl : LocalBounds m L periodic loc h) :
    Bounded (uniformBounds m) m.β h := by
  refine ⟨fun x => ⟨(hl.2.1 x).1,(hl.2.1 x).2.trans (le_max_right 1 m.z)⟩,fun i => ⟨?_,?_⟩⟩
  · rcases (h.supp i).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    apply le_trans _ (le_max_right 1 (siteVolume m ⌊m.r⌋₊))
    exact site_count hl _ (loc x) fun y hy j => Nat.le_floor ((hl.2.2 i).2 x hx y hy j)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos m.temp]
    exact (mul_le_mul_of_nonneg_left (hl.2.2 i).1 m.temp.le).trans (le_max_right 1 _)

end Barrier

