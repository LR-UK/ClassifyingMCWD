module
public import MCWDClassification.CompactFibreCardinalityUpperBound
public import MCWDClassification.NoncriticalInfiniteFibreMultiplicity
public import FunctionTheory.Analytic.CompactCriticalPoints

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- The analytic degree on an open target is bounded by the ACTUAL
boundary fibre cardinality at every regular boundary value. Interior
critical points are allowed. Compactness derives confinement of nearby
fibres; a nearby regular value is selected in the genuine target using
boundary closure and the derived finite critical-value exception. -/
theorem analytic_degree_le_boundary_fibre_encard
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hK : IsCompact (closure (U : Set ℂ)))
    (hf : AnalyticOnNhd ℂ f (closure (U : Set ℂ)))
    (hnc : ∀ p ∈ closure (U : Set ℂ),¬ ∀ᶠ w in 𝓝 p,f w = f p)
    (hm : MapsTo f U V) (d : ℕ)
    (hdegree : ∀ w : V,fibreMultiplicity f U w = (d : ℕ∞))
    {y : ℂ} (hy : y ∈ frontier (V : Set ℂ))
    (hd : ∀ p ∈ closure (U : Set ℂ),f p = y → deriv f p ≠ 0) :
    (d : ℕ∞) ≤ (frontier (U : Set ℂ) ∩ f ⁻¹' {y}).encard := by
  classical
  let E := f '' {p ∈ closure (U : Set ℂ) | deriv f p = 0}
  have hE : E.Finite :=
    (FunctionTheory.finite_critical_points_of_locally_nonconstant hK hf hnc).image f
  have hyE : y ∉ E := by
    rintro ⟨p,⟨hp,hzero⟩,hpy⟩
    exact hd p hp hpy hzero
  have hupper := compact_analytic_fibre_eventually_encard_le_of_noncritical_fibre hK hf y hd
  have hycl : y ∈ closure (V : Set ℂ) := frontier_subset_closure hy
  have hynotV : y ∉ (V : Set ℂ) := by
    rw [frontier,V.isOpen.interior_eq] at hy
    exact hy.2
  obtain ⟨w,⟨hwupper,hwE⟩,hwV⟩ := mem_closure_iff_nhds.mp hycl
    ({w | (closure (U : Set ℂ) ∩ f ⁻¹' {w}).encard ≤
      (closure (U : Set ℂ) ∩ f ⁻¹' {y}).encard} ∩ Eᶜ)
    (inter_mem hupper (hE.isClosed.isOpen_compl.mem_nhds hyE))
  have hwreg : ∀ p ∈ (U : Set ℂ) ∩ f ⁻¹' {w},deriv f p ≠ 0 := by
    intro p hp hzero
    exact hwE ⟨p,⟨subset_closure hp.1,hzero⟩,hp.2⟩
  have hfibre : closure (U : Set ℂ) ∩ f ⁻¹' {y} =
      frontier (U : Set ℂ) ∩ f ⁻¹' {y} := by
    apply Subset.antisymm
    · rintro p ⟨hp,hpy⟩
      refine ⟨?_,hpy⟩
      rw [frontier,U.isOpen.interior_eq]
      refine ⟨hp,?_⟩
      intro hpU
      exact hynotV (hpy ▸ hm hpU)
    · rintro p ⟨hp,hpy⟩
      exact ⟨frontier_subset_closure hp,hpy⟩
  calc
    (d : ℕ∞) = fibreMultiplicity f U w := (hdegree ⟨w,hwV⟩).symm
    _ = ((U : Set ℂ) ∩ f ⁻¹' {w}).encard :=
      fibreMultiplicity_eq_encard_of_noncritical_fibre (hf.mono subset_closure) hwreg
    _ ≤ (closure (U : Set ℂ) ∩ f ⁻¹' {w}).encard :=
      encard_mono (inter_subset_inter_left _ subset_closure)
    _ ≤ (closure (U : Set ℂ) ∩ f ⁻¹' {y}).encard := hwupper
    _ = (frontier (U : Set ℂ) ∩ f ⁻¹' {y}).encard := congrArg Set.encard hfibre

end MCWDClassification
