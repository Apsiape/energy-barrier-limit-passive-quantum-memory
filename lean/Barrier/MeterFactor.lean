import Barrier.MeterIdle
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d : Sites Ω} {W P : I → Finset Ω}
open Register

namespace Batch
variable (Q : ∀ i, POVM (Piece d (W i)))
variable (hw : ∀ i, W i ⊆ P i) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))

include hd in
theorem factor (i : I) (z : Table.Words Q) (a b : Config d) :
    (all Q).effect z a b =
      (if restrictCfg (P i \ W i) a = restrictCfg (P i \ W i) b then
        (Q i).effect ((split Q i z).1) (restrictCfg (W i) a) (restrictCfg (W i) b) *
        (outside (P := P) Q i (hw i)).effect (split Q i z).2
          (restrictCfg (P i)ᶜ a) (restrictCfg (P i)ᶜ b)
      else 0) := by
  let f (j : I) := (Q j).effect (z j) (restrictCfg (W j) a) (restrictCfg (W j) b)
  let u := erase (P i) a
  let v := erase (P i) b
  change (if restrictCfg (idle W) a = restrictCfg (idle W) b then (1:ℂ) else 0) *
    (∏ j, f j) = if _ then f i * ((if restrictCfg (idle W) u = restrictCfg (idle W) v
    then (1:ℂ) else 0) * ∏ j : Others i,
      (Q j.val).effect (z j.val) (restrictCfg (W j.val) u) (restrictCfg (W j.val) v)) else 0
  rw [factor_prod f i]
  simp only [divide_idle hw hd i a b]
  have he (j : Others i) : (Q j.val).effect (z j.val) (restrictCfg (W j.val) u)
      (restrictCfg (W j.val) v) = f j.val := by
    unfold u v
    rw [other hw hd,other hw hd]
  simp_rw [he]
  by_cases h : restrictCfg (P i \ W i) a = restrictCfg (P i \ W i) b
  · simp only [h,true_and,ite_true,u,v]
    ring
  · simp [h]

end Batch

end Barrier.Assembly


