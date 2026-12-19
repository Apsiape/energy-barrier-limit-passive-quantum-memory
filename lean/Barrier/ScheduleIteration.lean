import Barrier.ScheduleSignal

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

def Iteration (X F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) (M τ b v : ℝ) (w : S → ℝ) (C : ℝ) :=
  ∀ N : ℝ, 0 ≤ N → Growth X F Λ M τ b v w N →
    Forcing X F Λ M τ b v w ((N+C)/2*v)

theorem Iteration.sharp (g : Admissible X F Λ) (hw : ∀ x, 0 < w x)
    (hm : 0 ≤ M) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ C)
    (h : Iteration X F Λ M τ b v w C) :
    Growth X F Λ M τ b v w C := by
  intro t p U R P T O x hu hp ht hx ho hO φ hφ
  rw [mul_assoc,mul_assoc,← mul_assoc (Real.exp _)]
  apply improve hc (start_signal g hm hb hv hw τ)
  · intro N hN h'
    exact Forcing.signal g hw (by positivity) (h _ hN h')
  intro N hN
  have he := hN hu hp ht hx ho hO φ hφ
  rwa [mul_assoc,mul_assoc,← mul_assoc (Real.exp _)] at he

theorem Iteration.delayed (g : Admissible X F Λ) (hw : ∀ x, 0 < w x)
    (hm : 0 ≤ M) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ C)
    (h : Iteration X F Λ M τ b v w C) :
    Response X F Λ M τ b w (fun _ => C*v*Real.exp (v*τ)*τ) := by
  have he : Forcing X F Λ M τ b v w ((C+C)/2*v) := h C hc (h.sharp g hw hm hb hv hc)
  rw [show (C+C)/2 = C by ring] at he
  intro t p U R P T O x hu hp ht hx ho hO
  let r := C*v*Real.exp (v*τ)*Real.exp (b*(p+t))*w x
  have hr : 0 ≤ r := by unfold r; have := hw x; positivity
  have ht' : t ≤ τ := (le_add_of_nonneg_left hp.time).trans ht
  have hf (s : ℝ) : HasDerivAt (fun z : ℝ => r*z) r s := by
    simpa using (hasDerivAt_id' s).const_mul r
  apply Cost.mono (b := C*v*Real.exp (v*τ)*τ*Real.exp (b*(p+t))*w x) (c := r*t)
  · apply backward_control g hx hf (by simp) hu hp _ ho hO
    intro s q A B D E Z ha hd heq hs hz hZ H K J hg
    apply (he ha hd (heq.le.trans ht) hx hz hZ hg).mono
    rw [heq]
    unfold r
    have := hw x
    have hh : s ≤ τ := hs.trans ht'
    gcongr
  apply (mul_le_mul_of_nonneg_left ht' hr).trans_eq
  unfold r
  ring

theorem close_base (g : Admissible X F Λ) (hx : Disjoint X F) (hm : 0 ≤ M)
    (hb : 0 ≤ b)
    (he : ∀ C, 0 ≤ C → Envelope X F Λ M τ b C →
      ∀ {t : ℝ} {U R : Alg d}, Run F Λ t U R → t ≤ τ →
        ∀ {H K J}, Λ H K J → Cost X F M (error U R J) (C*b/2 * Real.exp (b*t))) :
    Envelope X F Λ M τ b 1 := by
  intro t U R hu ht φ hφ
  apply improve zero_le_one (Q := fun c => 1 ≤ c ∧ Envelope X F Λ M τ b c)
    ⟨M+1,by linarith,by linarith,fun hu ht => (start_bound g hm hb τ hu ht).mono
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  · intro C hc h
    obtain ⟨h1,h⟩ := h
    refine ⟨by linarith,?_⟩
    intro t U R hu ht
    let f (u : ℝ) := 1 + C/2*(Real.exp (b*u)-1)
    have hf (u : ℝ) : HasDerivAt f (C*b/2 * Real.exp (b*u)) u := by
      convert! (((((hasDerivAt_id' u).const_mul b).exp.sub_const 1).const_mul
        (C/2)).const_add 1) using 1
      ring
    have hh := forward_control g hx hm hf (by simp [f]) hu
      (fun h' hu' => he C hc h h' (hu'.trans ht))
    apply hh.mono
    have hi := Real.one_le_exp_iff.mpr (mul_nonneg hb hu.time)
    unfold f
    linarith
  exact fun _ h => h.2 hu ht φ hφ


end Schedule
end Barrier


