import Barrier.ShellZones
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

def cost (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w : ℝ) (m : ℕ)
    (h : Interaction d) (ρ : Alg d) : ℝ :=
  let p : ℝ := 2*m
  let K := μ.β • energy h
  let Z := zone periodic loc R P w
  (4*p*avoid p K (Z 15) (target p K ρ) + physicalCost periodic loc R (Z 15) (Z 10) w m)/2

structure Comparison (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w : ℝ) (m : ℕ)
    (h : Interaction d) (ρ σ : Alg d) : Prop where
  state : State σ
  distance : variation ρ σ ≤ cost periodic loc R P w m h ρ
  gibbsForm : ∃ G : Alg d, Supported d (zone periodic loc R P w 10)ᶜ G ∧
    G.IsHermitian ∧ σ = gibbs 1 (μ.β • energy h + G)

theorem compare (hh : Physical μ L periodic loc h R) (hw : μ.r ≤ w)
    (hm : patchThreshold μ w ≤ m) (hρ : State ρ) :
    ∃ σ, Comparison periodic loc R P w m h ρ σ := by
  let Z := zone periodic loc R P w
  have h₀ := zero_le_one.trans (μ.range_ge.trans hw)
  have hp : region periodic loc (Z 10) (2*w) ∩ R ⊆ Z 15 :=
    zone_expand (Finset.Subset.refl _) (by norm_num;linarith)
  obtain ⟨G,hG,hG',hg,_,he⟩ := physical_comparison hh zone_sub zone_sub hw hp hm hρ
  exact ⟨_,hg,div_le_div_of_nonneg_right he (by norm_num),G,hG,hG',rfl⟩

theorem Comparison.info_le (g : Comparison periodic loc R P w m h ρ σ)
    (hh : Physical μ L periodic loc h R) (hw : μ.r ≤ w)
    (hx : X ⊆ zone periodic loc R P w i) (hij : i < j) (hj : j ≤ 10)
    (hy : X ⊆ zone periodic loc R P w j) :
    info σ hy ≤ tail μ X.card w := by
  obtain ⟨G,hG,hG',rfl⟩ := g.gibbsForm
  have h₀ := zero_le_one.trans (μ.range_ge.trans hw)
  have hF := Finset.compl_subset_compl.mpr
    (zone_mono (periodic := periodic) (loc := loc) (R := R) (P := P) h₀ hj)
  have hd := zone_far h₀ hx hij
  have he := physical_markov hh (hx.trans zone_sub) (outside hy)
    (fun x hx h => hd x hx (region_mono _ _ _ hw h)) (support_mono hG hF) hG'
  exact he.trans (tail_bound _ _ h₀ hd)

theorem Comparison.input_le (g : Comparison periodic loc R P w m h ρ σ)
    (hh : Physical μ L periodic loc h R) (hw : μ.r ≤ w) (hρ : State ρ)
    (hx : X ⊆ zone periodic loc R P w i) (hij : i < j) (hj : j ≤ 10)
    (hy : X ⊆ zone periodic loc R P w j) :
    info ρ hy ≤ noise μ X.card w (cost periodic loc R P w m h ρ) := by
  let e := cut d hy
  have hc := cmi_perturb (hρ.relabel e) (g.state.relabel e)
    (piece_log μ.dim (fun x h => hh.dim x (zone_sub (hx h))))
    (ε := cost periodic loc R P w m h ρ) (by rw [variation_relabel]; exact g.distance)
  exact hc.trans (add_le_add (g.info_le hh hw hx hij hj hy) le_rfl)

end Barrier.Shell


