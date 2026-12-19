import Barrier.CutPaths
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

variable {u : ℝ}

def UsesSegments (periodic : Bool) (loc : S → Point μ L) (N w M : ℕ)
    (C D q : ℝ) (G₀ : ℝ → Alg d) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∃ H : Alg d, variant H (G₀ u) ∧
    SegmentList periodic loc N w M C D (3*q+1+8*loadBound N w M C) H

theorem Path.expansion (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (hg : UsesSegments periodic loc N w M C D q G₀)
    {z : Point μ L} (hx : Supported d (Planar.radius periodic loc z e) X)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ)) :
    ∃ (m : ℕ) (T : ℕ → Alg d),
      (∑ n ∈ Finset.range (m+1), T n = carry A₀ B₀ t u X) ∧
      (∀ n, Supported d (Planar.radius periodic loc z (9*e+3*n)) (T n)) ∧
      ∑ n ∈ Finset.range (m+1), Real.exp (q*(3*n:ℝ)) * ‖T n‖ ≤
        2*Real.exp (32*loadBound N w M D)*
          Real.exp (24*loadBound N w M C*(e+1:ℝ))*‖X‖ := by
  have hf : Continuous (fun v => carry A₀ B₀ t v X) :=
    continuous_iff_continuousAt.mpr fun v => (ha.carry_deriv t v X).continuousAt
  have hi := ha.start t X
  have he := segment_bound hD periodic loc z (N := N) (r := w) (M := M)
    hc hd hq hu.1 (by linarith [ht.1,hu.2]) hf.continuousOn ∅
    (fun v hv _ => by
      obtain ⟨H,hv',hs⟩ := hg v ⟨ht.1.trans hv.1.le,hv.2.le.trans hu.2⟩
      exact ⟨H,G₀ v,ha.carry_deriv t v X,hv',hs⟩)
    (j := e) (by simpa only [hi] using hx)
  simpa only [hi] using he

def amp (N w M e : ℕ) (C D : ℝ) :=
  2*Real.exp (32*loadBound N w M D)*Real.exp (24*loadBound N w M C*(e+1:ℝ))

def loss (N w M : ℕ) (C : ℝ) := 24*loadBound N w M C

theorem Path.norm (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : UsesSegments periodic loc N w M C D 0 G₀)
    {z : Point μ L} (hx : Supported d (Planar.radius periodic loc z e) X)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ)) :
    ‖carry A₀ B₀ t u X‖ ≤ amp N w M e C D * ‖X‖ := by
  obtain ⟨m,T,he,_,hb⟩ := ha.expansion hD hc hd le_rfl hg hx ht hu
  rw [← he]
  apply (norm_sum_le _ _).trans
  simpa only [amp,zero_mul,Real.exp_zero,one_mul] using hb

theorem carry_sum (A B : ℝ → Op ι) (t u : ℝ) {α : Type} (I : Finset α) (X : α → Op ι) :
    carry A B t u (∑ i ∈ I, X i) = ∑ i ∈ I, carry A B t u (X i) := by
  simp only [carry,Finset.mul_sum,Finset.sum_mul]

theorem Path.shell_bound (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : UsesSegments periodic loc N w M C D 0 G₀)
    {z : Point μ L} (hz : ∀ n, Z n ⊆ Planar.radius periodic loc z (e+n))
    (hx : ∀ n, Supported d (Z n) (shell Z X n))
    (he : ∑ n ∈ Finset.range (L+1), shell Z X n = X)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ))
    (hq : loss N w M C ≤ q) :
    ‖carry A₀ B₀ t u X‖ ≤ amp N w M e C D * shellCost Z X q L := by
  conv_lhs => rw [← he,carry_sum]
  apply (norm_sum_le _ _).trans
  rw [shellCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  apply (ha.norm hD hc hd hg (Planar.supported_mono (hz n) (hx n)) ht hu).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [amp,amp,mul_assoc (2*_),← Real.exp_add, Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  unfold loss at hq
  nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) n)]

end Barrier.Thermal

