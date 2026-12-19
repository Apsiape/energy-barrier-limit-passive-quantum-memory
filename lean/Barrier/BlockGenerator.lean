import Barrier.BlockCorrection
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

variable {ι : Type} [Fintype ι] {j : ℕ} {q : Circuit d} {z : ℂ}

theorem bound_sum (V : ι → Alg d) (hc : ∀ i, ProductBound (V i) c) :
    ProductBound (∑ i, V i) (Fintype.card ι * c) := by
  intro φ b hb hφ
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hc i φ b hb hφ)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

namespace Circuit

structure Layout (q : Circuit d) (a : Bounds) (β : ℝ) (j : ℕ) (ι : Type) [Fintype ι] where
  cuts : Interaction d
  bands : Interaction d
  restricted : Interaction d
  cut_eq : q.cut = β • energy cuts
  band_eq : q.band = β • energy bands
  thin_eq : q.thin = β • energy restricted
  cut_ok : ActiveBound a β cuts
  band_ok : ActiveBound a β bands
  thin_ok : ActiveBound a β restricted
  roots : ι → Finset S
  terms : ι → Alg d
  small : ∀ i, Small a d (roots i)
  supp : ∀ i, Supported d (roots i) (terms i)
  size : ∀ i, ‖terms i‖ ≤ a.J₀
  total : q.full-q.cut = ∑ i, terms i
  agreement : ∀ i, ∀ n < j,
    (ad q.cut ^ n) (terms i) = (ad q.thin ^ n) (terms i)

def charge (a : Bounds) (n j : ℕ) := (n:ℝ)*(8*(1/2:ℝ)^j*termCost a)

theorem charge_nn (a : Bounds) (n j : ℕ) : 0 ≤ charge a n j := by
  have := termCost_pos a
  unfold charge
  positivity

theorem Layout.post_turns (h : Layout q a β j ι) (z : ℂ) :
    Turns a (q.post z) (‖z‖+‖z‖) := by
  rw [post,h.band_eq,h.thin_eq]
  have ht := Turns.next (z := z) (Turns.next (z := -z) Turns.nil h.band_ok) h.thin_ok
  simpa using ht

theorem Layout.bound (h : Layout q a β j ι) (hz : ‖z‖*speed a ≤ 1/4) :
    ProductBound (q.generator z) (charge a (Fintype.card ι) j) := by
  rw [generator,h.total]
  have he (K : Alg d) : cKick K (-z) (∑ i, h.terms i) =
      ∑ i, cKick K (-z) (h.terms i) := by simp only [cKick,Matrix.mul_sum,Matrix.sum_mul]
  rw [he,he,← Finset.sum_sub_distrib,map_sum]
  apply bound_sum
  intro i
  have ht := (bound_local (h.small i) (h.supp i)).increase
    (mul_le_mul_of_nonneg_left (h.size i) (multiplier_pos _).le)
  have hl : Localizes (h.roots i) (h.terms i) := by
    obtain ⟨M,hm⟩ := h.supp i
    rw [hm]
    exact embed_local _ _
  rw [h.cut_eq,h.thin_eq]
  apply (h.post_turns z).compare (by linarith) h.cut_ok h.thin_ok (h.small i).1 hl
    (termCost_pos a).le ht (by rw [norm_neg]; exact hz)
  intro n hn
  rw [← h.cut_eq,← h.thin_eq]
  exact h.agreement i n hn

end Circuit

end Barrier.Block


