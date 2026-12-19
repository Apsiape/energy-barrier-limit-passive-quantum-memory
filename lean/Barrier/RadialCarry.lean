import Barrier.RadialCost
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


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

def spread (N w M : ℕ) (C q : ℝ) := loss N w M C + (q+1)*9

def growth (N w M : ℕ) (C D : ℝ) := 4*amp N w M 0 C D

theorem growth_nonneg (N w M : ℕ) (C D : ℝ) : 0 ≤ growth N w M C D := by
  unfold growth amp
  positivity

theorem spread_nonneg (N w M : ℕ) (hc : 0 ≤ C) (hq : 0 ≤ q) :
    0 ≤ spread N w M C q := by
  have h := loadBound_nonneg N w M hc
  unfold spread loss
  positivity

theorem Path.radial_atom (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (hg : UsesSegments periodic loc N w M C D (q+1) G₀)
    (hx : Supported d (Planar.radius periodic loc z e) X)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ)) :
    radial periodic loc z q (carry A₀ B₀ t u X) ≤
      growth N w M C D * (Real.exp (spread N w M C q * e) * ‖X‖) := by
  obtain ⟨m,T,he,hs,hb⟩ := ha.expansion hD hc hd (by positivity) hg hx ht hu
  apply (radial_le he q periodic loc z).trans
  calc
    _ ≤ 4*Real.exp ((q+1)*(9*e:ℝ)) *
        ∑ n ∈ Finset.range (m+1), Real.exp ((q+1)*(3*n:ℝ)) * ‖T n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      apply (Thermal.radial_atom (hs n) hq).trans_eq
      push_cast
      rw [mul_add (q+1),Real.exp_add]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
      unfold growth amp spread loss
      rw [Nat.cast_zero,show 24*loadBound N w M C*(e+1:ℝ) =
        24*loadBound N w M C*(0+1) + 24*loadBound N w M C*e by ring,
        Real.exp_add,add_mul (24*loadBound _ _ _ _) ((q+1)*9),Real.exp_add,
        ← mul_assoc (q+1) 9]
      ring

theorem Path.radial_bound (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (hg : UsesSegments periodic loc N w M C D (q+1) G₀)
    (z : Point μ L) (X : Alg d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ)) :
    radial periodic loc z q (carry A₀ B₀ t u X) ≤
      growth N w M C D * radial periodic loc z (spread N w M C q) X := by
  have he := radial_sum periodic loc z X
  conv_lhs => rw [← he,carry_sum]
  apply (shell_sum_cost _ _ _ _ _).trans
  rw [radial,shellCost,Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => ha.radial_atom hD hc hd hq hg
    (shell_supported (radius_mono _ _ _) X n) ht hu

theorem radial_segment (hm : Multiplicity root M) (hl : NearAxes periodic root lines w)
    (hn : lines.card ≤ N) (h₀ : ∀ i, radial periodic loc (root i) 0 (V i) ≤ C)
    (h₁ : ∀ i, radial periodic loc (root i) (weightRate Q) (V i) ≤ D) :
    SegmentList periodic loc N w M C D Q (∑ i, V i) := by
  let Z := fun i => Planar.radius periodic loc (root i)
  refine ⟨τ,Fin (L+1),inferInstance,inferInstance,root,lines,
    fun i n => shell (Z i) (V i) n.val,fun _ n => n.val,?_,hm,hl,hn,
    fun i n => shell_supported (radius_mono _ _ _) _ _,?_,?_⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact (radial_sum periodic loc (root i) (V i)).symm.trans
      (Fin.sum_univ_eq_sum_range (fun n => shell (Z i) (V i) n) (L+1)).symm
  · intro i
    have h := h₀ i
    rw [radial,shellCost,← Fin.sum_univ_eq_sum_range] at h
    simpa only [zero_mul,Real.exp_zero,one_mul,Z] using h
  intro i
  have h := h₁ i
  rw [radial,shellCost,← Fin.sum_univ_eq_sum_range] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro n _
  dsimp only [Z,weightRate]
  ring_nf

end Barrier.Thermal

