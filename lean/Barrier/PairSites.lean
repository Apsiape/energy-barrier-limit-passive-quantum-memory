import Barrier.ReferenceComparison

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open NormedSpace


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}

variable {m : ℕ}


def pairSites (d : Sites S) (P : Finset S) :
    Piece d P × Piece d Pᶜ ≃ Config d where
  toFun z x := if h : x ∈ P then z.1 ⟨x,h⟩ else z.2 ⟨x,Finset.mem_compl.mpr h⟩
  invFun a := (restrictCfg P a,restrictCfg Pᶜ a)
  left_inv z := by
    refine Prod.ext ?_ ?_
    · funext x; simp [restrictCfg,x.property]
    funext x; simp [restrictCfg,Finset.mem_compl.mp x.property]
  right_inv a := by funext x; simp [restrictCfg]

theorem pair_left (d : Sites S) (P : Finset S) (H : Op (Piece d P)) :
    QIT.reindexHom (pairSites d P) (embed d P H) = H ⊗ₖ (1 : Op (Piece d Pᶜ)) := by
  let e := pairSites d P
  have hi (z : Piece d P × Piece d Pᶜ) : restrictCfg P (e z) = z.1 :=
    congrArg Prod.fst (e.symm_apply_apply z)
  ext i j
  have he : (∀ x ∉ P, e i x = e j x) ↔ i.2 = j.2 := by
    constructor
    · intro h
      funext x
      simpa [e,pairSites,Finset.mem_compl.mp x.property] using h x (Finset.mem_compl.mp x.property)
    intro h x hx
    simp [e,pairSites,hx,h]
  change (if ∀ x ∉ P, e i x = e j x then H (restrictCfg P (e i)) (restrictCfg P (e j)) else 0) =
    H i.1 j.1 * (1 : Op (Piece d Pᶜ)) i.2 j.2
  rw [hi,hi,Matrix.one_apply]
  simp only [he,mul_ite,mul_one,mul_zero]

theorem pair_right (d : Sites S) (P : Finset S) (T : Op (Piece d Pᶜ)) :
    QIT.reindexHom (pairSites d P) (embed d Pᶜ T) = (1 : Op (Piece d P)) ⊗ₖ T := by
  let e := pairSites d P
  have hi (z : Piece d P × Piece d Pᶜ) : restrictCfg Pᶜ (e z) = z.2 :=
    congrArg Prod.snd (e.symm_apply_apply z)
  ext i j
  have he : (∀ x ∉ Pᶜ, e i x = e j x) ↔ i.1 = j.1 := by
    constructor
    · intro h
      funext x
      simpa [e,pairSites,x.property] using h x (by simp)
    intro h x hx
    have hx' : x ∈ P := by simpa using hx
    simp [e,pairSites,hx',h]
  change (if ∀ x ∉ Pᶜ, e i x = e j x then T (restrictCfg Pᶜ (e i)) (restrictCfg Pᶜ (e j)) else 0) =
    (1 : Op (Piece d P)) i.1 j.1 * T i.2 j.2
  rw [hi,hi,Matrix.one_apply]
  simp only [he,ite_mul,one_mul,zero_mul]

theorem whole_lattice (P : Finset S) {H : Op (Piece d P)} (hh : H.IsHermitian)
    {ρ : Alg d} (hρ : State ρ) (hm : 0 < m) :
    let p : ℝ := 2*m
    let e := pairSites d P
    let K := embed d P H
    ∃ σ : Op (Piece d Pᶜ), State σ ∧ traceNorm (ρ.submatrix e e - gibbs 1 H ⊗ₖ σ) ≤
      2*p * avoid p K P (target p K ρ) := by
  apply reference_comparison _ hh (pair_left d P H) _ hρ hm
  rintro _ ⟨T,rfl⟩
  exact ⟨_,pair_right d P T⟩

end Schatten
end Barrier

