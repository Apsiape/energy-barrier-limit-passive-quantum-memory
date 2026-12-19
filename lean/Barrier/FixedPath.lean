import Barrier.FullRank
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

theorem fixed_full [Nonempty A] [Nonempty S] {M : SuperC S} {W : Op S}
    (hc : CPTP M) (hw : IsStrictlyPositive W) (hm : M W = W)
    {ρ : Op (A × S)} (hp : ρ.PosDef) : (extend M ρ).PosDef := by
  let X := (1:Op A) ⊗ₖ W
  have hx : IsStrictlyPositive X := by
    let φ : Op S →⋆ₐ[ℂ] Op (A × S) := QIT.oneKron
    exact ⟨map_nonneg φ hw.nonneg,hw.isUnit.map φ⟩
  obtain ⟨a,ha,he⟩ := lower_bound hp hx.posDef.isHermitian
  have hh : (extend M (ρ - a • X)).PosSemidef := by
    obtain ⟨F,hf⟩ := hc
    rw [show ⇑M = F.act from funext hf]
    exact extend_pos F (sub_nonneg.mpr he).posSemidef
  rw [extend_sub,show extend M X = X from extend_fixed A hm] at hh
  exact ((hx.smul ha).of_le (sub_nonneg.mp hh.nonneg)).posDef

theorem scaled_gibbs (β : ℝ) (H : Op S) : gibbs β H = gibbs 1 (β • H) := by
  simp [gibbs,partition,boltz]

variable {d : Sites S} {b : Bath} {F : Tests d}
  {M : ℝ → SuperC (Config d)} {R : Propagator (Config d)}

theorem faithful_time {H : Alg d} (hh : (β • H).IsHermitian)
    (hd : Dynamics b β H F M R) (ht : 0 ≤ t)
    {ρ : Op (A × Config d)} (h : State ρ) (hp : ρ.PosDef) :
    (extend (R t 0) ρ).PosDef := by
  have := h.left.inhabited
  have := h.right.inhabited
  have hg := stationary hd.evolves (hd.generator.mono fun _ hs => hs.2) le_rfl ht
  rw [scaled_gibbs] at hg
  exact fixed_full (hd.channels 0 t le_rfl ht) (gibbs_faithful hh).2 hg hp

end Barrier.Production

