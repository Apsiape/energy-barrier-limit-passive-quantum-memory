import Barrier.BlockProducts
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

def termCost (a : Bounds) := multiplier a * a.J₀
def speed (a : Bounds) := 2*a.m₀*a.I₀*termCost a

theorem termCost_pos (a : Bounds) : 0 < termCost a :=
  mul_pos (multiplier_pos _) (zero_lt_one.trans_le a.hJ)

theorem speed_pos (a : Bounds) : 0 < speed a := by
  have : 0 < a.I₀ := a.hI
  have : 0 < a.m₀ := a.hm
  have := termCost_pos a
  unfold speed
  positivity

theorem term_bound (hh : ActiveBound a β h) (i : Fin h.count) :
    ProductBound (β • h.term i) (termCost a) :=
  (bound_local (hh.small i) (support_scalar (h.localTerm i) _)).increase
    (mul_le_mul_of_nonneg_left (hh.2 i).2 (multiplier_pos _).le)

theorem local_step (hh : ActiveBound a β h) (i : Fin h.count)
    (ht : ProductBound T u) (hu : 0 ≤ u) :
    ProductBound (bracket (β • h.term i) T) (2*termCost a*u) := by
  have hi := term_bound hh i
  exact ((hi.mul ht hu).sub (ht.mul hi (termCost_pos a).le)).increase (by linarith)

def Growth (a : Bounds) (φ : Alg d →L[ℂ] ℂ) (v c : ℝ) :=
  ∀ k : ℕ, ∀ P : Finset S, P.card ≤ (k+1)*a.m₀ → ∀ T : Alg d, Localizes P T →
    ∀ u : ℝ, 0 ≤ u → ProductBound T u → ‖φ T‖ ≤ v^(k+1)*u*c

theorem initial (a : Bounds) (hc : 0 ≤ c) (hφ : TestsProduct φ c) : Growth a φ 1 c := by
  intro k P _ T _ u _ ht
  simpa using ht φ c hc hφ

theorem active_touch (hh : ActiveBound a β h) (P : Finset S) :
    (touching h P).card ≤ P.card*a.I₀ :=
  Finset.card_biUnion_le_card_mul _ _ _ fun x _ => (hh.1 x).2

theorem Growth.iterate (hφ : Growth a φ v c) (hv : 0 < v) (hc : 0 ≤ c)
    (hh : ActiveBound a β h) (n k : ℕ) (P : Finset S) (hs : P.card ≤ (k+1)*a.m₀)
    (T : Alg d) (hx : Localizes P T) (u : ℝ) (hu : 0 ≤ u) (ht : ProductBound T u) :
    (k.factorial:ℝ) * ‖φ ((ad (β • energy h) ^ n) T)‖ ≤
      speed a ^ n * ((n+k).factorial:ℝ) * (v^(n+k+1)*u*c) := by
  induction n generalizing k P T u with
  | zero =>
    simpa using mul_le_mul_of_nonneg_left (hφ k P hs T hx u hu ht) (Nat.cast_nonneg k.factorial)
  | succ n ih =>
    let D := ad (β • energy h) ^ n
    let Y := fun i => bracket (β • h.term i) T
    have hp := speed_pos a
    have hj := termCost_pos a
    have hstep (i : Fin h.count) :
        ((k+1).factorial:ℝ) * ‖φ (D (Y i))‖ ≤
        speed a ^ n * ((n+(k+1)).factorial:ℝ) * (v^(n+(k+1)+1)*(2*termCost a*u)*c) := by
      have hl : (h.supp i ∪ P).card ≤ (k+1+1)*a.m₀ := by
        apply (Finset.card_union_le _ _).trans
        rw [Nat.succ_mul (k+1)]
        exact (Nat.add_le_add (hh.2 i).1 hs).trans_eq (Nat.add_comm _ _)
      exact ih (k+1) _ hl _ (local_bracket (local_scale (term_local h i) β) hx)
        _ (by positivity) (local_step hh i ht hu)
    have ha : ((touching h P).card:ℝ) ≤ ((k:ℝ)+1)*a.m₀*a.I₀ := by
      exact_mod_cast (active_touch hh P).trans (Nat.mul_le_mul_right a.I₀ hs)
    rw [pow_succ, mul_apply_eq_comp, ad_apply, bracket_sum h β P T hx, map_sum,map_sum]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) + 1 by positivity)
    rw [← mul_assoc, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul,
      ← Nat.factorial_succ]
    calc
      _ ≤ ((k+1).factorial:ℝ) * ∑ i ∈ touching h P, ‖φ (D (Y i))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ _i ∈ touching h P,
          speed a ^ n * ((n+(k+1)).factorial:ℝ) * (v^(n+(k+1)+1)*(2*termCost a*u)*c) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hstep i
      _ ≤ (((k:ℝ)+1)*a.m₀*a.I₀) *
          (speed a ^ n * ((n+(k+1)).factorial:ℝ) * (v^(n+(k+1)+1)*(2*termCost a*u)*c)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by
        rw [show n+1+k = n+(k+1) by omega, pow_succ (speed a)]
        unfold speed
        push_cast
        ring

end Barrier.Block


