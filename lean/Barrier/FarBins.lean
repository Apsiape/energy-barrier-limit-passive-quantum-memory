import Barrier.EchoVariation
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

theorem projection_gain (h : Separated periodic z z' j) (hq : 0 ≤ q)
    (loc : S → Point μ L) (X Y : Alg d) :
    ‖bracket X Y‖ ≤ 2*Real.exp (-q*j)*Real.exp (-(spanLen periodic L (diag false z z'):ℝ))*
      radial periodic loc z (q+3) X*radial periodic loc z' (q+3) Y := by
  let f := fun i => distAxis periodic (z i) (z' i)
  obtain ⟨i,hi,hm⟩ := (Finset.univ : Finset (Fin μ.D)).exists_max_image f
    ⟨first μ,Finset.mem_univ _⟩
  have he : j ≤ (f i:ℝ) := by
    obtain ⟨k,hk⟩ := h
    exact hk.trans (Nat.cast_le.mpr (hm k (Finset.mem_univ _)))
  have hj : Separated periodic z z' (f i:ℝ) := ⟨i,le_rfl⟩
  have hd : (spanLen periodic L (diag false z z'):ℝ) ≤ 3*(f i:ℝ) := by
    have H (k) : spanLen periodic L (offset z z' k) ≤ f i := by
      rw [offset,span_axis]
      exact hm k (Finset.mem_univ _)
    exact_mod_cast (show spanLen periodic L (diag false z z') ≤ 3*f i from
      diagonal_window false periodic L (H _) (H _))
  apply (radial_bracket hj (show 0 ≤ q+3 by positivity) loc X Y).trans
  apply mul_le_mul_of_nonneg_right _ (radial_nonneg _ _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ (radial_nonneg _ _ _ _ _)
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith

theorem far_bins (hD : μ.D = 2) (hm : Multiplicity root M)
    (hl : NearAxes periodic root lines w) (hn : lines.card ≤ N)
    (hs : ∀ i, Separated periodic (root i) z j) (hq : 0 ≤ q)
    (hv : ∀ i, radial periodic loc (root i) (q+3) (V i) ≤ C) (hc : 0 ≤ C)
    (Y : Alg d) :
    ‖bracket (∑ i, V i) Y‖ ≤
      4 * loadBound N w M C * Real.exp (-q*j) * radial periodic loc z (q+3) Y := by
  obtain ⟨W,hW,hW'⟩ := widen hl hn
  let k := profile periodic root z false
  let f := fun i => radial periodic loc (root i) (q+3) (V i)
  have hb : BinBound k f (loadBound N w M C) := by
    intro n
    rw [← Finset.sum_filter]
    apply (Finset.sum_le_sum fun i _ => hv i).trans
    rw [Finset.sum_const,nsmul_eq_mul,loadBound,binBudget]
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast (axes_count hD hm hW periodic false z n).trans
      (Nat.mul_le_mul_right (26*M) hW')
  have hd := bin_sum (loadBound_nonneg N w M hc) hb (fun n => Real.exp (-(n:ℝ)))
    (fun _ => (Real.exp_pos _).le) sum_decay
  have he : bracket (∑ i, V i) Y = ∑ i, bracket (V i) Y := by
    rw [bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
    rfl
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => projection_gain (hs i) hq loc (V i) Y).trans
  simp only [← Finset.sum_mul,mul_assoc (2*_) (Real.exp _),← Finset.mul_sum]
  have hy := radial_nonneg periodic loc z (q+3) Y
  apply mul_le_mul_of_nonneg_right _ hy
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Real.exp (-q*j))).trans_eq (by ring)

end Barrier.Thermal

