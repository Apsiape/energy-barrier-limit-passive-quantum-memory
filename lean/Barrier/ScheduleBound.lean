import Barrier.ScheduleForward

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

def Envelope (X F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) (M τ b C : ℝ) :=
  ∀ {t : ℝ} {U R : Alg d}, Run F Λ t U R → t ≤ τ →
    Cost X F M U (C * Real.exp (b*t))

def Response (X F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) (M τ b : ℝ) (w : S → ℝ) (f : ℝ → ℝ) :=
  ∀ {t p : ℝ} {U R P T O : Alg d} {x : S},
    Run F Λ t U R → Run F Λ p P T → p+t ≤ τ →
    x ∉ F → Supported d {x} O → O ∈ unitary (Alg d) →
    Cost X F M (P*error U R O) (f t * Real.exp (b*(p+t)) * w x)

theorem start_bound (g : Admissible X F Λ) (hm : 0 ≤ M) (hb : 0 ≤ b) (τ : ℝ) :
    Envelope X F Λ M τ b M := by
  have := config_ne d
  intro t U R h _ φ hφ
  apply (hφ.bound _).trans
  rw [CStarRing.norm_of_mem_unitary (h.units g).1,mul_one]
  exact le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr (mul_nonneg hb h.time))

theorem initial_error (h : Run F Λ t U R) (hp : Run F Λ p P T) (g : Admissible X F Λ)
    {O : Alg d} (ho : O ∈ unitary (Alg d)) :
    ‖P*error U R O‖ ≤ 2 := by
  have := config_ne d
  obtain ⟨hu,hr,_⟩ := h.units g
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (hp.units g).1,one_mul]
  apply (norm_sub_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (mul_mem ho hu),
    CStarRing.norm_of_mem_unitary (mul_mem hu (mul_mem (mul_mem (adj_unitary hr) ho) hr))]
  norm_num


end Schedule
end Barrier


