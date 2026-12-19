import Barrier.Decode
import Barrier.Storage

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {S E : Type} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {P : SuperC S} {V : Matrix (S × E) S ℂ} {q : ℕ}

def equiprobable (hq : 0 < q) : Prior q where
  p := fun _ => (q:ℝ)⁻¹
  nonneg := fun _ => by positivity
  norm := by simp [hq.ne']

theorem uniform_entry (hq : 0 < q) (enc : Fin q → Op S) :
    cq (equiprobable hq) enc = Matrix.of (fun i j : Fin q × S =>
      if i.1 = j.1 then (q : ℂ)⁻¹ * enc i.1 i.2 j.2 else 0) := by
  ext
  simp [cq,equiprobable]

theorem uniform_output_block (hq : 0 < q) (hv : IsDilation P V) (enc : Fin q → Op S)
    (i j : Fin q) :
    block (leftTwo (output V (cq (equiprobable hq) enc))) i j =
      if i = j then (q : ℂ)⁻¹ • P (enc i) else 0 := by
  have ht : block (cq (equiprobable hq) enc) i j =
      if i = j then (q : ℂ)⁻¹ • enc i else 0 := by
    ext a b : 1
    by_cases hij : i = j <;> simp [block,uniform_entry,hij]
  change dropR (V * block (cq (equiprobable hq) enc) i j * Vᴴ) = _
  rw [ht]
  split
  · rw [Matrix.mul_smul,Matrix.smul_mul,← hv.2]
    ext
    simp [dropR,Finset.mul_sum]
  · ext
    simp [dropR]

def pairLaw (q : ℕ) (P : SuperC S) (enc dec : Fin q → Op S) (i : Fin q × Fin q) :=
  (q : ℂ)⁻¹ * trace (dec i.2 * P (enc i.1))

/-- Read the decoding POVM by a local isometry. Forgetting its work space can
only lower mutual information with the reference. -/
theorem decoder_data (hq : 0 < q) (hv : IsDilation P V) (enc dec : Fin q → Op S)
    (hs : ∀ i, State (enc i)) (hd : ∀ i, (dec i).PosSemidef) (hc : ∑ i, dec i = 1) :
    let T := leftTwo (output V (cq (equiprobable hq) enc))
    let M := diagonal (pairLaw q P enc dec)
    State M ∧ H T - H (dropL T) ≤ H M - H (dropL M) := by
  intro T M
  let Z : POVM S := ⟨q,dec,hd,hc⟩
  obtain ⟨W,hw,he⟩ := Z.meter_exists
  let Y := extend (fun X => W * X * Wᴴ) T
  have ht : State T := ((cq_state (equiprobable hq) hs).extend_iso hv.1).pair
  have hy : State Y := ht.extend_iso hw
  have heq : leftTwo Y = M := by
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    change dropR (W * block T i j * Wᴴ) x y = _
    rw [he, show block T i j = _ from uniform_output_block hq hv enc i j]
    by_cases hij : i = j <;> by_cases hxy : x = y <;>
      simp [M,pairLaw,hij,hxy,Z,trace_smul]
  have hm := mi_drop hy
  have hmi : mi Y = mi T := mi_iso hw ht
  have hl : dropR (leftTwo Y) = dropR T := by
    have hl' : dropR (leftTwo Y) = dropR Y := by
      ext
      simp [dropR,leftTwo,Fintype.sum_prod_type]
    rw [hl']
    ext i j : 1
    exact trace_iso hw (block T i j)
  rw [hmi,mi,hl,heq,mi] at hm
  exact ⟨heq ▸ hy.pair,by linarith⟩

theorem decode_bound (hq : 0 < q) (hv : IsDilation P V) (enc dec : Fin q → Op S)
    (hs : ∀ i, State (enc i)) (hd : ∀ i, (dec i).PosSemidef) (hc : ∑ i, dec i = 1)
    (he : 1 - (∑ i, (trace (dec i * P (enc i))).re) / (q : ℝ) ≤ 1/16) :
    let T := leftTwo (output V (cq (equiprobable hq) enc))
    H T - H (dropL T) ≤ omegaD q (1/16) := by
  obtain ⟨hm,hh⟩ := decoder_data hq hv enc dec hs hd hc
  have hs' : 1 - ∑ i, (pairLaw q P enc dec (i,i)).re ≤ 1/16 := by
    have hq' : (q : ℂ)⁻¹ = (↑((q:ℝ)⁻¹) : ℂ) := by simp
    simp only [pairLaw,hq',Complex.re_ofReal_mul,← Finset.mul_sum]
    rwa [mul_comm,← div_eq_mul_inv]
  have ht := decode_entropy hm hs'
  rw [Fintype.card_fin] at ht
  exact hh.trans ht

theorem information_gap {A : Type} [Fintype A] [DecidableEq A] (ρ : Op (A × S × E)) :
    mi (leftTwo ρ) - mi (ends ρ) =
      H (ends ρ) - H (dropL (ends ρ)) - (H (leftTwo ρ) - H (dropL (leftTwo ρ))) := by
  have he : dropR (leftTwo ρ) = dropR (ends ρ) := by
    ext a b : 1
    simp [dropR,ends,leftTwo]
    exact Finset.sum_comm
  rw [mi,mi,he]
  ring

/-- The fixed 1/16 thresholds leave a positive linear coefficient even with
the general quantum conditional-entropy modulus on both sides. -/
theorem secret_lower : SecretLower := by
  refine ⟨secretGap,secretGap_pos,?_⟩
  intro S E _ _ _ _ P V hv k hk ht y hy
  obtain ⟨enc,dec,hs,hd,hc,he,hpriv⟩ := ht
  have hq : 0 < 2^k := by positivity
  let ρ := cq (equiprobable hq) enc
  have hr : State ρ := cq_state _ hs
  have ho : State (output V ρ) := hr.extend_iso hv.1
  have hpr : variation (ends (output V ρ)) (flat (2^k) ⊗ₖ dropL (ends (output V ρ))) ≤ 1/16 := by
    unfold ρ
    rw [uniform_entry]
    exact hpriv
  have h₁ := secrecy_entropy hq ho.outer hpr
  have h₂ := decode_bound hq hv enc dec hs hd hc he
  obtain ⟨Z,hZ⟩ := hy
  have hb := (advantage_le Z hv.1 hr).trans (hZ _ ρ hr)
  rw [advantage,information_gap] at hb
  refine (secretGap_bound hk).trans ?_
  dsimp only [ρ] at *
  linarith

theorem theoremB_of_bell_and_records (ha : TheoremA_statement) (hr : HighRecords)
    (hb : BellLower) : TheoremB_statement :=
  theoremB_of_records ha hr secret_lower hb

end Barrier
