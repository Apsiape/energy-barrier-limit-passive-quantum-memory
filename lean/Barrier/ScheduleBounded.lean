import Barrier.ScheduleResidual

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Schedule
open Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


variable {Λ : Alg d → Alg d → Alg d → Prop}


theorem ordered (h : Plan (Lists a d X F w) t U R V W)
    (hw : ∀ x, 0 < w x) (hm : 0 ≤ M) (hx : Disjoint X F) :
    Cost X F M (U-V*Wᴴ*R) (Real.exp (Propagation.rate a X w t*t)-1) := by
  have g := admissible a d w hx
  have ht := (h.run F).time
  have hb : Envelope X F (Lists a d X F w) M t (Propagation.rate a X w t) 1 := envelope a d hw hm hx ht
  let b := Propagation.rate a X w t
  have hf (s : ℝ) : HasDerivAt (fun z => Real.exp (b*z)-1) (b*Real.exp (b*s)) s := by
    simpa [mul_comm] using (((hasDerivAt_id' s).const_mul b).exp.sub_const 1)
  have he : Cost X F M (U*Rᴴ-V*Wᴴ) (Real.exp (b*t)-1) := by
    apply residual g hm hf (by simp) h
    intro s A B h' hlt H K J hl
    apply (control_error hw hm hx ht zero_le_one hb h' hlt hl).mono
    have := Propagation.rate_nonneg a X hw ht
    unfold b
    gcongr
    linarith
  obtain ⟨_,hr,hs⟩ := (h.run F).units g
  have hh := he.absorb hm (one_support _ _) hs (one_mem _) hr
  rwa [Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc U,show Rᴴ * R = 1 from hr.1,
    Matrix.mul_one] at hh

end Schedule
end Barrier


