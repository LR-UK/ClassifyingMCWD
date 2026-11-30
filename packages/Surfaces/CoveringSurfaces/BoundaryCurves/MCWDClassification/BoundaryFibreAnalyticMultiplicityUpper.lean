module
public import MCWDClassification.AnalyticDegreeBoundaryFibreBound
public import MCWDClassification.MeromorphicCompactUniformValence
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- The nearby FULL analytic multiplicity on an open source is bounded by
the ACTUAL boundary fibre at a regular value omitted by the source image.
No properness, constant degree, or Jordan source boundary is required. -/
theorem compact_analytic_source_eventual_multiplicity_le_boundary_fibre
    {f : ℂ → ℂ} (D : TopologicalSpace.Opens ℂ)
    (hK : IsCompact (closure (D : Set ℂ)))
    (hf : AnalyticOnNhd ℂ f (closure (D : Set ℂ)))
    (hnc : ∀ p ∈ closure (D : Set ℂ),¬ ∀ᶠ w in 𝓝 p,f w = f p)
    (y : ℂ) (hnot : y ∉ f '' (D : Set ℂ))
    (hd : ∀ p ∈ closure (D : Set ℂ),f p = y → deriv f p ≠ 0) :
    ∀ᶠ w in 𝓝 y,fibreMultiplicity f D w ≤ (frontier (D : Set ℂ) ∩ f ⁻¹' {y}).encard := by
  let E := f '' {p ∈ closure (D : Set ℂ) | deriv f p = 0}
  have hE : E.Finite :=
    (FunctionTheory.finite_critical_points_of_locally_nonconstant hK hf hnc).image f
  have hyE : y ∉ E := by
    rintro ⟨p,⟨hp,hzero⟩,hpy⟩
    exact hd p hp hpy hzero
  have hupper := compact_analytic_fibre_eventually_encard_le_of_noncritical_fibre hK hf y hd
  have hfibre : closure (D : Set ℂ) ∩ f ⁻¹' {y} = frontier (D : Set ℂ) ∩ f ⁻¹' {y} := by
    apply Subset.antisymm
    · rintro p ⟨hp,hpy⟩
      refine ⟨?_,hpy⟩
      rw [frontier,D.isOpen.interior_eq]
      exact ⟨hp,fun hpD => hnot ⟨p,hpD,hpy⟩⟩
    · rintro p ⟨hp,hpy⟩
      exact ⟨frontier_subset_closure hp,hpy⟩
  filter_upwards [hupper,hE.isClosed.isOpen_compl.mem_nhds hyE] with w hwupper hwE
  have hwreg : ∀ p ∈ (D : Set ℂ) ∩ f ⁻¹' {w},deriv f p ≠ 0 := by
    intro p hp hzero
    exact hwE ⟨p,⟨subset_closure hp.1,hzero⟩,hp.2⟩
  calc
    fibreMultiplicity f D w = ((D : Set ℂ) ∩ f ⁻¹' {w}).encard :=
      fibreMultiplicity_eq_encard_of_noncritical_fibre (hf.mono subset_closure) hwreg
    _ ≤ (closure (D : Set ℂ) ∩ f ⁻¹' {w}).encard :=
      encard_mono (inter_subset_inter_left _ subset_closure)
    _ ≤ (closure (D : Set ℂ) ∩ f ⁻¹' {y}).encard := hwupper
    _ = _ := congrArg Set.encard hfibre
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual nonconstant meromorphic specialization on the SAME compact
regular source closure, retaining possible critical points elsewhere. -/
theorem compact_regular_source_eventual_multiplicity_le_boundary_fibre
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (D : TopologicalSpace.Opens ℂ) (hK : IsCompact (closure (D : Set ℂ)))
    (hreg : closure (D : Set ℂ) ⊆ f.regularSet)
    (y : ℂ) (hnot : y ∉ f.representative '' (D : Set ℂ))
    (hd : ∀ p ∈ closure (D : Set ℂ),f.representative p = y → deriv f.representative p ≠ 0) :
    ∀ᶠ w in 𝓝 y,MCWDClassification.fibreMultiplicity f.representative D w ≤
      (frontier (D : Set ℂ) ∩ f.representative ⁻¹' {y}).encard :=
  MCWDClassification.compact_analytic_source_eventual_multiplicity_le_boundary_fibre D hK
    (f.analyticOnNhd_regularSet.mono hreg) (fun p _ => f.not_eventually_const hn p) y hnot hd
end WanderingDynamics.PlaneMeromorphicMap
