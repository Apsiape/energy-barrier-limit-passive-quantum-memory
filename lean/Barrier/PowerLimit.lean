import Barrier.EdgePower

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open Filter Topology MeasureTheory

theorem edgePower_faithful {ρ : Op A} (hp : ρ.PosDef) (t : ℝ) :
    edgePower ρ t = mpow ρ (edgePoint t) := by
  let h := hp.isHermitian
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have he (X : Op A) : flow (U X) (edgePoint t) = U (flow X (edgePoint t)) :=
    flow_map U.toStarAlgHom X _
  rw [edgePower_diag h,mpow,QIT.mlog,h.cfc_eq,IsHermitian.cfc,he,
    flow,← diagonal_smul,Matrix.exp_diagonal,Pi.exp_def]
  apply congrArg U
  apply congrArg diagonal
  funext i
  have hi : 0 < h.eigenvalues i := hp.eigenvalues_pos i
  change scalarEdge t (h.eigenvalues i) =
    NormedSpace.exp (edgePoint t * (Real.log (h.eigenvalues i) : ℂ))
  rw [scalarEdge,abs_of_pos hi,Complex.cpow_def_of_ne_zero
    (by exact_mod_cast hi.ne'),← Complex.ofReal_log hi.le,Complex.exp_eq_exp_ℂ,mul_comm]

theorem state_limit {α β : Type} [TopologicalSpace β] {l : Filter α} {ρ : Op A}
    (h : State ρ) {F : Op A → β} (hc : ContinuousOn F {σ | State σ})
    {f : α → Op A} (ht : Tendsto f l (𝓝 ρ)) (hs : ∀ᶠ x in l, State (f x)) :
    Tendsto (fun x => F (f x)) l (𝓝 (F ρ)) :=
  (hc ρ h).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hs⟩)

theorem edgePower_gram {ρ : Op A} (h : State ρ) (t : ℝ) :
    edgePower ρ t * (edgePower ρ t)ᴴ = ρ ∧ (edgePower ρ t)ᴴ * edgePower ρ t = ρ := by
  obtain ⟨f,hf,hs⟩ := faithful_path h
  have hv := state_limit h (edgePower_cont t) hf (hs.mono fun _ h => h.1)
  have hu := (show Continuous (fun X : Op A => Xᴴ) by fun_prop).continuousAt.tendsto.comp hv
  constructor
  · apply tendsto_nhds_unique (hv.mul hu)
    apply hf.congr'
    filter_upwards [hs] with x hx
    exact (by rw [edgePower_faithful hx.2,mpow_gram' hx.2] :
      f x = edgePower (f x) t * (edgePower (f x) t)ᴴ)
  · apply tendsto_nhds_unique (hu.mul hv)
    apply hf.congr'
    filter_upwards [hs] with x hx
    exact (by rw [edgePower_faithful hx.2,mpow_gram hx.2] :
      f x = (edgePower (f x) t)ᴴ * edgePower (f x) t)

theorem edgePower_unit {ρ : Op A} (h : State ρ) (t : ℝ) :
    hsSq (edgePower ρ t) = 1 := by
  rw [hsSq,(edgePower_gram h t).2,h.2,Complex.one_re]

theorem edgePower_relabel {ρ : Op A} (h : State ρ) (e : B ≃ A) (t : ℝ) :
    edgePower (ρ.submatrix e e) t = (edgePower ρ t).submatrix e e := by
  let φ := QIT.reindexHom e
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hf (f : ℝ → ℝ) (hh : Continuous f) :
      φ (cfc f ρ) = cfc f (φ ρ) :=
    StarAlgHom.map_cfc φ f ρ hh.continuousOn hc h.1.isHermitian (h.relabel e).1.isHermitian
  change edgePower (φ ρ) t = φ (edgePower ρ t)
  rw [edgePower,edgePower,map_add,map_smul,hf (fun x => (scalarEdge t x).re) (Complex.continuous_re.comp (scalarEdge_cont _)),
    hf (fun x => (scalarEdge t x).im) (Complex.continuous_im.comp (scalarEdge_cont _))]

end Barrier

