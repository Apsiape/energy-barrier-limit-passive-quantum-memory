import Barrier.SiteShell
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}



def balls (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (n : ℕ) :=
  region periodic loc P (n:ℝ) ∩ R

theorem balls_mono (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) :
    Monotone (balls periodic loc R P) := fun _ _ h =>
  Finset.inter_subset_inter (region_mono _ _ _ (Nat.cast_le.mpr h)) (Finset.Subset.refl _)

theorem balls_last (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (hp : P.Nonempty) : balls periodic loc R P L = R := by
  obtain ⟨x,hx⟩ := hp
  refine Finset.Subset.antisymm Finset.inter_subset_right fun y hy =>
    Finset.mem_inter.mpr ⟨mem_region.mpr ⟨x,hx,fun k => ?_⟩,hy⟩
  apply Nat.cast_le.mpr
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem wave_support {H : Alg d} (hh : Supported d R H) (t : ℝ) :
    Supported d R (wave H t) :=
  support_iff_miss.mpr fun x hx i j =>
    (((support_iff_miss.mp hh x hx i j).smul_left Complex.I).smul_left t).exp_left

theorem physical_support (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hx : Supported d P X) (t : ℝ) :
    Supported d R (LightCone.evolve (μ.β • energy h) X t) := by
  have he : Supported d R (μ.β • energy h) := by
    have he : inside h μ.β R = μ.β • energy h := by
      rw [inside_eq,energy,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => ite_eq_left (hl.live i)
    rw [← he]
    exact inside_support _ _ _
  exact support_prod (support_prod (wave_support he t) (support_mono hx hp)) (wave_support he (-t))

theorem physical_shell (hl : Physical μ L periodic loc h R) (hp : P ⊆ R) (hne : P.Nonempty)
    (hx : Supported d P X) (t : ℝ) :
    let Z := balls periodic loc R P
    let Y := LightCone.evolve (μ.β • energy h) X t
    (∀ n, Supported d (Z n) (shell Z Y n)) ∧
      ∑ n ∈ Finset.range (L+1), shell Z Y n = Y := by
  intro Z Y
  refine ⟨shell_supported (balls_mono _ _ _ _) Y,shell_exact ?_⟩
  unfold Z
  rw [balls_last periodic loc R hne]
  exact physical_support hl hp hx t

end Barrier.LightCone

