import Barrier.Fuse

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem readLeft_close (P : POVM (E × F)) {X X' : Op ((A × B) × E)}
    {Y : Op ((C × D) × F)} (h : State X) (g : State X') (hy : State Y) :
    variation (readLeft P (fuse X Y)) (readLeft P (fuse X' Y)) ≤ variation X X' := by
  refine variation_map (fun M => readLeft P (fuse M Y))
    (fun _ hm => (fuse_state hm hy).readLeft_state P) ?_ h g
  intro U V t
  have he : fuse (U+t • V) Y = fuse U Y + t • fuse V Y := by
    ext
    simp [fuse,paired,add_mul,mul_assoc]
  rw [he,readLeft_mix]

theorem common_conditional {T T' : Op ((A × C) × E)} (h : State T) (g : State T')
    (he : unchanged T = unchanged T') :
    H T - H T' ≤ omegaD (Fintype.card A) (variation T T') := by
  let e := (Equiv.prodComm (C × E) A).trans (Equiv.prodAssoc A C E).symm
  have hx := conditional_continuity (h.relabel e) (g.relabel e)
  have hf : dropR (T.submatrix e e) = dropR (T'.submatrix e e) := he
  rw [conditional,conditional,H_relabel h,H_relabel g,hf,sub_sub_sub_cancel_right,
    variation_relabel] at hx
  exact (le_abs_self _).trans hx

theorem readCost_change (P : POVM (E × F)) {X X' : Op ((A × B) × E)}
    {Y : Op ((C × D) × F)} (h : State X) (g : State X') (hy : State Y) (he : dropL X = dropL X') :
    readCost P (fuse X Y) - readCost P (fuse X' Y) ≤
      omegaD (Fintype.card A) (variation X X') := by
  have hf := fixed_marginal P X X' Y he
  have hh := common_conditional ((fuse_state h hy).readLeft_state P)
    ((fuse_state g hy).readLeft_state P) hf
  have hl : dropL (readLeft P (fuse X Y)) = dropL (readLeft P (fuse X' Y)) := by
    have hm (T : Op ((A × C) × Fin P.count)) : dropL T = dropL (unchanged T) := by
      ext i j : 1
      simp [dropL,unchanged,regroup,Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hm, hf, ← hm]
  have := h.left.left.inhabited
  rw [readCost,readCost,hl,sub_sub_sub_cancel_right]
  exact hh.trans (omegaD_mono (by exact_mod_cast (Fintype.card_pos (α := A)))
    (variation_nonneg ((fuse_state h hy).readLeft_state P) ((fuse_state g hy).readLeft_state P))
    (readLeft_close P h g hy) (variation_le_one h g))

def radius (ρ σ : Op A) := Real.sqrt (variation ρ σ * (2 - variation ρ σ))

theorem radius_le_one {ρ σ : Op A} (_h : State ρ) (_g : State σ) : radius ρ σ ≤ 1 := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨zero_le_one,by nlinarith [sq_nonneg (variation ρ σ - 1)]⟩

theorem State.live_sqrt {ρ : Op A} (h : State ρ) : dropR (doubled (CFC.sqrt ρ)) = ρ := by
  rw [doubled_live,sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]

theorem formation_change_left {ρ σ : Op (A × B)} {ζ : Op (C × D)}
    (h : State ρ) (g : State σ) (hz : State ζ) :
    EF (paired ρ ζ) - EF (paired σ ζ) ≤ omegaD (Fintype.card A) (radius ρ σ) := by
  obtain ⟨X,hx,hr,hl,ht⟩ := coupling h g
  have hp := fuse_pure g.canonical_pure hz.canonical_pure
  obtain ⟨P,he⟩ := optimal_readCost hp
  have hh := EF_le_readCost (fuse_state hx hz.canonical_pure.1) P
  rw [fuse_marginal,hr,hz.live_sqrt] at hh
  rw [fuse_marginal,g.live_sqrt,hz.live_sqrt] at he
  have he' : dropL X = dropL (doubled (CFC.sqrt σ)) := by
    rw [hl,doubled_primed,sqrt_adj,CFC.sqrt_mul_sqrt_self _ g.1.nonneg]
  have hk := readCost_change P hx g.canonical_pure.1 hz.canonical_pure.1 he'
  rw [he] at hk
  have := h.left.inhabited
  exact ((sub_le_sub hh le_rfl).trans hk).trans
    (omegaD_mono (by exact_mod_cast (Fintype.card_pos (α := A)))
      (variation_nonneg hx g.canonical_pure.1) ht (radius_le_one h g))

theorem formation_change {ρ σ : Op (A × B)} {ζ : Op (C × D)}
    (h : State ρ) (g : State σ) (hz : State ζ) :
    EF (paired ρ ζ) - EF (paired σ ζ) ≤ omegaD (smaller A B) (radius ρ σ) := by
  rw [smaller]
  rcases le_total (Fintype.card A) (Fintype.card B) with ha | hb
  · rw [min_eq_left ha]
    exact formation_change_left h g hz
  · rw [min_eq_right hb,← (h.paired_state hz).EF_swap,← (g.paired_state hz).EF_swap]
    have ht := formation_change_left h.swapped g.swapped hz.swapped
    have he : radius (swap ρ) (swap σ) = radius ρ σ := by
      rw [radius,radius,swap,swap,variation_relabel]
    rw [he] at ht
    exact ht

theorem radius_symm (ρ σ : Op A) : radius ρ σ = radius σ ρ := by
  have hh : variation ρ σ = variation σ ρ := by
    rw [variation,variation,← neg_sub σ ρ,traceNorm,traceNorm,conjTranspose_neg,neg_mul_neg]
  rw [radius,radius,hh]

theorem formation_continuity {ρ σ : Op (A × B)} {ζ : Op (C × D)}
    (h : State ρ) (g : State σ) (hz : State ζ) :
    |EF (paired ρ ζ) - EF (paired σ ζ)| ≤ omegaD (smaller A B) (radius ρ σ) := by
  have hu := formation_change g h hz
  rw [radius_symm σ ρ] at hu
  exact abs_sub_le_iff.mpr ⟨formation_change h g hz,hu⟩

end Barrier
