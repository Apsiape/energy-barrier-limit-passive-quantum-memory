import Barrier.PassCMI
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

def sectionAt (σ : Op (A × Y × B)) (i : Y) : Op (A × B) :=
  σ.submatrix (fun p => (p.1,i,p.2)) (fun p => (p.1,i,p.2))

theorem sections_sum (σ : Op (A × Y × B)) : ∑ i, sectionAt σ i = ends σ := by
  ext
  simp [sectionAt,Matrix.sum_apply,ends]

theorem section_pos {σ : Op (A × Y × B)} (hs : State σ) (i : Y) :
    (sectionAt σ i).PosSemidef := hs.1.submatrix _

theorem extension_sum {σ : Op (A × Y × B)} (hs : State σ)
    (hd : ∀ a b i j u v, i ≠ j → σ (a,i,u) (b,j,v) = 0) :
    cmi σ = ∑ i, contribution (sectionAt σ i) := by
  let F := sectionAt σ
  let e : (A × B) × Y ≃ A × Y × B :=
    ⟨fun p => (p.1.1,p.2,p.1.2),fun p => ((p.1,p.2.2),p.2.1),fun _ => rfl,fun _ => rfl⟩
  have e0 : σ.submatrix e e = blockDiagonal F := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    by_cases hij : i = j
    · subst j
      simp [e,F,sectionAt]
    simp [e,blockDiagonal_apply,hij,fun a b u v => hd a b i j u v hij]
  have h0 := H_relabel hs e
  rw [e0] at h0
  have hs0 := hs.relabel e
  rw [e0] at hs0
  have e1 : leftTwo σ = blockDiagonal (fun i => dropR (F i)) := by
    ext ⟨a,i⟩ ⟨a',j⟩
    by_cases hij : i = j
    · subst j
      simp [F,sectionAt,leftTwo,dropR]
    simp [leftTwo,dropR,blockDiagonal_apply,hij,fun a b u v => hd a b i j u v hij]
  let c := Equiv.prodComm B Y
  have e2 : (dropL σ).submatrix c c = blockDiagonal (fun i => dropL (F i)) := by
    ext ⟨b,i⟩ ⟨b',j⟩
    by_cases hij : i = j
    · subst j
      simp [F,sectionAt,dropL,c]
    simp [c,dropL,blockDiagonal_apply,hij,fun a b u v => hd a b i j u v hij]
  have h2 := H_relabel hs.right c
  rw [e2] at h2
  have hs2 := hs.right.relabel c
  rw [e2] at hs2
  have hs1 := hs.pair
  rw [e1] at hs1
  have e3 : dropR (dropL σ) = diagonal (fun i => trace (F i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [F,sectionAt,dropL,dropR,trace,Fintype.sum_prod_type]
      exact Finset.sum_comm
    simp [dropL,dropR,hij,fun a b u v => hd a b i j u v hij]
  have e4 (i : Y) : ((trace (F i)).re : ℂ) = trace (F i) := by
    have hh := (section_pos hs i).isHermitian
    have hr := hh.trace_eq_sum_eigenvalues
    change (trace (F i)) = _ at hr
    rw [hr, Complex.re_sum]
    simp
  have h3 := H_of_roots hs.right.left (fun i => (trace (F i)).re) (by
    rw [e3, charpoly_diagonal]
    simp only [e4])
  change cmi σ = ∑ i, contribution (F i)
  rw [cmi, ← h0, ← h2, e1, H_blocks _ hs0, H_blocks _ hs1, H_blocks _ hs2, h3]
  simp only [contribution, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Barrier.Uniform

