import Barrier.Coupling

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {n : ℕ}

def average (p : Prior n) (ρ : Fin n → Op A) := ∑ i, p.p i • ρ i

def shannon (p : Prior n) := ∑ i, Real.negMulLog (p.p i)

/-- Entropy of the final register given the first. -/
def conditional (ρ : Op (A × B)) := H ρ - H (dropR ρ)

theorem cq_dropL (p : Prior n) (ρ : Fin n → Op A) : dropL (cq p ρ) = average p ρ := by
  ext a b : 1
  simp [average,dropL,cq,Matrix.sum_apply,Complex.real_smul]

theorem cq_entropy (p : Prior n) (ρ : Fin n → Op A) (h : ∀ i, State (ρ i)) :
    H (cq p ρ) = (∑ i, p.p i * H (ρ i)) + shannon p := by
  have hs := cq_state p h
  let e := Equiv.prodComm A (Fin n)
  have he : (cq p ρ).submatrix e e = blockDiagonal fun i => p.p i • ρ i := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [e, cq, blockDiagonal_apply, Complex.real_smul]
  have hs' := hs.relabel e
  rw [he] at hs'
  rw [← H_relabel hs e, he, H_blocks _ hs']
  simp only [H_scale (h _).1.isHermitian, fun i => (h i).2, Complex.one_re, one_mul,
    Finset.sum_add_distrib, shannon]

def copyFlag (n : ℕ) (A : Type) [DecidableEq A] : Matrix (Fin n × A × Fin n) (Fin n × A) ℂ :=
  Matrix.of fun i j => if i.2.2 = i.1 then if j = (i.1,i.2.1) then 1 else 0 else 0

theorem copyFlag_iso : (copyFlag n A)ᴴ * copyFlag n A = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single (j,y,j)]
  · simp [copyFlag,one_apply]
  · rintro ⟨l,z,m⟩ _ h
    have hh : copyFlag n A (l,z,m) (j,y) = 0 := by
      by_cases he : m = l
      · subst m
        have ht : (j,y) ≠ (l,z) := by
          intro ht
          cases ht
          exact h rfl
        simp [copyFlag,ht]
      · simp [copyFlag,he]
    rw [hh,mul_zero]
  · simp

theorem copyFlag_entry (T : Op (Fin n × A)) (i j : Fin n × A × Fin n) :
    (copyFlag n A * T * (copyFlag n A)ᴴ) i j =
      if i.2.2 = i.1 then if j.2.2 = j.1 then T (i.1,i.2.1) (j.1,j.2.1) else 0 else 0 := by
  by_cases hi : i.2.2 = i.1 <;> by_cases hj : j.2.2 = j.1 <;>
    simp [Matrix.mul_apply,copyFlag,hi,hj,ite_mul,mul_ite]

/-- Copying the flag and applying strong subadditivity bounds the entropy
increase under mixing by the Shannon entropy of the label. -/
theorem entropy_average_le (p : Prior n) (ρ : Fin n → Op A) (h : ∀ i, State (ρ i)) :
    H (average p ρ) ≤ (∑ i, p.p i * H (ρ i)) + shannon p := by
  let T := cq p ρ
  let S := copyFlag n A * T * (copyFlag n A)ᴴ
  let e := Equiv.prodComm A (Fin n)
  have ht : State T := cq_state p h
  have hs : State S := ht.iso copyFlag_iso
  have ha : leftTwo S = T := by
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    by_cases hij : i = j <;> simp [leftTwo,dropR,S,copyFlag_entry,T,cq,hij]
  have hb : dropL S = T.submatrix e e := by
    ext ⟨x,i⟩ ⟨y,j⟩ : 1
    by_cases hij : i = j
    · simp [dropL,S,copyFlag_entry,T,e,cq,hij]
    · simp [dropL,S,copyFlag_entry,T,e,cq,hij,Ne.symm hij]
  have hc : dropR (dropL S) = average p ρ := by
    rw [hb]
    exact cq_dropL p ρ
  have hm := hs.cmi_nonneg
  have hh : H S = H T := H_iso copyFlag_iso ht
  rw [cmi, ha, hc, hb, H_relabel ht e, hh] at hm
  rw [← cq_entropy p ρ h]
  change H (average p ρ) ≤ H T
  linarith

theorem conditional_mix (p : Prior n) (ρ : Fin n → Op (A × B)) (h : ∀ i, State (ρ i)) :
    (∑ i, p.p i * conditional (ρ i)) ≤ conditional (average p ρ) ∧
    conditional (average p ρ) ≤ (∑ i, p.p i * conditional (ρ i)) + shannon p := by
  let f i := dropR (ρ i)
  have hf (i) : State (f i) := (h i).left
  have hh : leftTwo (cq p ρ) = cq p f := by
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    by_cases hij : i = j <;> simp [leftTwo,dropR,cq,f,hij,Finset.mul_sum]
  have hm := (cq_state p h).cmi_nonneg
  have he : dropR (average p ρ) = average p f := by
    ext a b : 1
    simp [average,dropR,f,Matrix.sum_apply,Finset.smul_sum]
    exact Finset.sum_comm
  rw [cmi,hh,cq_entropy p f hf,cq_entropy p ρ h,cq_dropL, he] at hm
  have hl : ∑ i, p.p i * H (f i) ≤ H (average p f) := H_concave p f hf
  have hu := entropy_average_le p ρ h
  have hx : (∑ i, p.p i * conditional (ρ i)) =
      (∑ i, p.p i * H (ρ i)) - ∑ i, p.p i * H (f i) := by
    simp [conditional, f, mul_sub,Finset.sum_sub_distrib]
  rw [hx,conditional,he]
  constructor <;> linarith

theorem conditional_bounds {ρ : Op (A × B)} (h : State ρ) :
    -Real.log (Fintype.card B) ≤ conditional ρ ∧ conditional ρ ≤ Real.log (Fintype.card B) := by
  have hu := h.mi_nonneg
  rw [mi] at hu
  rw [conditional]
  constructor <;> linarith [h.entropy_triangle,h.right.entropy_dim]

end Barrier
