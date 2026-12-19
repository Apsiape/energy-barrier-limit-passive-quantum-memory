import Barrier.PlanarPath

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

variable {τ : Type} [Fintype τ]
variable {M : ℕ} {root : τ → Point μ L}


abbrev Code := Bool × Fin 13

def signed (n : ℕ) (b : Bool) : ℤ := if b then (n:ℤ) else -(n:ℤ)

def value (L n : ℕ) (c : Code) := signed n c.1 - ((c.2.val:ℤ)-6)*L

theorem code_exists {d : ℤ} (periodic : Bool) (L : ℕ) (h : d.natAbs ≤ 3*L)
    (hl : 0 < L) : ∃ c : Code, d = value L (spanLen periodic L d) c := by
  obtain ⟨k,_,hk⟩ := span_attain periodic L d
  have hb := span_abs periodic L d
  have h₁ : -6 ≤ k := by
    by_contra! hn
    have he := mul_lt_mul_of_pos_right hn (show 0 < (L:ℤ) by omega)
    omega
  have h₂ : k ≤ 6 := by
    by_contra! hn
    have he := mul_lt_mul_of_pos_right hn (show 0 < (L:ℤ) by omega)
    omega
  let i : Fin 13 := ⟨(k+6).toNat,by omega⟩
  have hi : (i.val:ℤ)-6 = k := by dsimp [i]; omega
  by_cases ht : 0 ≤ d+k*L
  · exact ⟨(true,i),by simp only [value,signed,ite_true,hi]; omega⟩
  exact ⟨(false,i),by simp only [value,signed,Bool.false_eq_true,ite_false,hi]; omega⟩

theorem diag_abs (steep : Bool) (a z : Point μ L) :
    (diag steep a z).natAbs ≤ 3*L := by
  have := (a (first μ)).isLt
  have := (a (second μ)).isLt
  have := (z (first μ)).isLt
  have := (z (second μ)).isLt
  cases steep <;> simp [diag,diagonalStep,offset] <;> omega

def fixed (μ : Micro) (axis : Bool) : Fin μ.D := if axis then first μ else second μ

theorem diag_unique (hD : μ.D = 2) (steep axis : Bool) {a b z : Point μ L}
    (he : diag steep a z = diag steep b z)
    (hc : a (fixed μ axis) = b (fixed μ axis)) : a = b := by
  have hg := congrArg Fin.val hc
  funext i
  apply Fin.ext
  rcases axis_cases hD i with rfl|rfl <;> cases steep <;> cases axis <;>
    simp [diag,diagonalStep,offset,fixed] at hg he <;> omega

end Barrier.Planar

