import Barrier.UniformMap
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





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}


variable {z u c ε δ x₀ : ℝ} {g n : ℕ}

/-- The same choice works for all the levels in a subdivision, even when
the crossing count is bounded only by a quadratic volume estimate. -/
structure Ready (B : Layout) (μ : Micro) (w : ℕ) (V : ℝ) : Prop where
  scale : Scale μ (w/204)
  size : ∃ x, Large B μ x ∧ widthRatio B μ * x ≤ ((w/204:ℕ):ℝ) ∧ V ≤ Real.exp x

theorem log_width (B : Layout) (μ : Micro) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → 1 ≤ Real.log H →
      ∀ w : ℕ, C*Real.log H ≤ (w:ℝ) → Ready B μ w (K*H^2) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((large_eventually B μ).and ((eventually_ge_atTop K).and
      (eventually_ge_atTop (⌊μ.r⌋₊:ℝ))))
  obtain ⟨h₀,h₁,h₂⟩ := hT T le_rfl
  have ht := h₀.start
  have ht' : 0 < T := by linarith
  have hv := widthRatio_lb B μ
  have hv' : 0 < widthRatio B μ := by linarith
  refine ⟨204*(widthRatio B μ*(T+2)+1),by positivity,?_⟩
  intro H hH hlog w hw
  let x := T+2*Real.log H
  have hx : T ≤ x := by unfold x; linarith
  have hg : widthRatio B μ*x ≤ ((w/204:ℕ):ℝ) := by
    have hh : x ≤ (T+2)*Real.log H := by
      unfold x
      linarith [mul_le_mul_of_nonneg_left hlog ht'.le]
    have hr : (w:ℝ) ≤ 204*(((w/204:ℕ):ℝ)+1) := by exact_mod_cast (show w ≤ 204*(w/204+1) by omega)
    linarith [mul_le_mul_of_nonneg_left hh hv'.le]
  have htg : T ≤ ((w/204:ℕ):ℝ) :=
    hx.trans ((le_mul_of_one_le_left (ht'.le.trans hx) (by linarith : 1 ≤ widthRatio B μ)).trans hg)
  refine ⟨⟨?_,?_⟩,x,(hT x hx).1,hg,?_⟩
  · exact_mod_cast (ht'.trans_le htg)
  · exact_mod_cast (h₂.trans htg)
  · unfold x
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hH, sq]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp T] : K ≤ Real.exp T)
      (by positivity)

end Band
end Barrier.Thermal


