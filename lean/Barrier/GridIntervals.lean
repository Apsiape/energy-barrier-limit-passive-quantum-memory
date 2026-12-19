import Barrier.LocalConclusion
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

/-- A balanced partition of a coordinate axis. Endpoints are half-open. -/
def cut (L n k : ℕ) := k * (L / n) + min k (L % n)

def lo (L : ℕ) (i : Fin n) := cut L n i.val
def hi (L : ℕ) (i : Fin n) := cut L n (i.val+1)

theorem cut_last (hn : 0 < n) : cut L n n = L := by
  rw [cut,min_eq_right (Nat.mod_lt L hn).le, Nat.div_add_mod]

theorem increasing (L n : ℕ) : Monotone (cut L n) := by
  intro a b hab
  unfold cut
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (min_le_min_right _ hab)

theorem earlier (hij : i < j) : hi L i ≤ lo L j :=
  increasing L n (show i.val + 1 ≤ j.val from hij)

theorem endpoint (L : ℕ) (i : Fin n) : hi L i ≤ L :=
  (increasing L n (show i.val + 1 ≤ n from i.isLt)).trans_eq
    (cut_last (Nat.zero_lt_of_lt i.isLt))

theorem widths (L : ℕ) (i : Fin n) :
    lo L i + L / n ≤ hi L i ∧ hi L i ≤ lo L i + L / n + 1 := by
  unfold lo hi cut
  rw [Nat.add_mul,one_mul]
  omega

def cell (i : Fin n) (x : Fin L) : Prop :=
  lo L i ≤ x.val ∧ x.val < hi L i

theorem locate (hn : 0 < n) (x : Fin L) : ∃ i : Fin n, cell i x := by
  have h : ∃ k, x.val < cut L n k := ⟨n,by rw [cut_last hn]; exact x.isLt⟩
  let k := Nat.find h
  have hk : x.val < cut L n k := Nat.find_spec h
  have hn' : k ≤ n := Nat.find_min' h (by rw [cut_last hn]; exact x.isLt)
  have hp : 0 < k := by
    by_contra! hz
    rw [show k = 0 by omega] at hk
    simp [cut] at hk
  refine ⟨⟨k-1,by omega⟩, Nat.le_of_not_gt (Nat.find_min h (show k-1 < k by omega)),?_⟩
  change x.val < cut L n (k-1+1)
  rwa [Nat.sub_add_cancel hp]

theorem unique (h₁ : cell i x) (h₂ : cell j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (not_lt_of_ge ((earlier h).trans h₂.1) h₁.2)
  · exact h
  · exact False.elim (not_lt_of_ge ((earlier h).trans h₁.1) h₂.2)

theorem quotient (h₁ : 0 < h) (h₂ : h ≤ L) :
    let n := L / h
    0 < n ∧ n*h ≤ L ∧ h ≤ L/n ∧ L/n+1 ≤ 2*h := by
  intro n
  have hn : 0 < n := Nat.div_pos h₂ h₁
  have hm : n*h ≤ L := Nat.div_mul_le_self L h
  refine ⟨hn,hm,(Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm]),?_⟩
  have hl : L < (n+1)*h := by
    rw [Nat.add_mul,one_mul]
    have ht := Nat.mod_add_div L h
    rw [mul_comm h] at ht
    have hu := Nat.mod_lt L h₁
    unfold n
    omega
  have ht : L/n < 2*h := (Nat.div_lt_iff_lt_mul hn).mpr
    (hl.trans_le (by nlinarith [Nat.mul_le_mul_right h hn]))
  omega

end Barrier.Grid


