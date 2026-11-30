module
public import MCWDClassification.CompactPhysicalAnalyticImage

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Compactness excludes ALL source points outside the named neighbourhoods
of the central fibre. The actual image germ is exactly the union of their
actual restricted images; no equality of extending curves is substituted. -/
theorem compact_image_eventually_eq_union_local_images
    {ι : Type*} {f : ℂ → ℂ} {K : Set ℂ} {y : ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (O : ι → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hcover : K ∩ f ⁻¹' {y} ⊆ ⋃ i, O i) :
    ∀ᶠ z in 𝓝 y, z ∈ f '' K ↔ z ∈ ⋃ i, f '' (K ∩ O i) := by
  have hbad : IsCompact (f '' (K \ ⋃ i, O i)) :=
    (hK.diff (isOpen_iUnion hO)).image_of_continuousOn (hf.mono sdiff_subset)
  have hybad : y ∉ f '' (K \ ⋃ i, O i) := by
    rintro ⟨p, hp, hpy⟩
    exact hp.2 (hcover ⟨hp.1, hpy⟩)
  filter_upwards [hbad.isClosed.isOpen_compl.mem_nhds hybad] with z hz
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpO : p ∈ ⋃ i, O i := by
      by_contra h
      exact hz ⟨p, ⟨hp, h⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpO
    exact mem_iUnion.mpr ⟨i, p, ⟨hp, hi⟩, rfl⟩
  · intro hz
    obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.mp hz
    exact ⟨p, hp.1, hpy⟩

/-- Once physical image regularity has been DERIVED, every retained regular
source branch has exactly that physical germ. This supplies the existing
common-edge side-alignment interface without a common-edge premise. -/
theorem actual_conformal_branch_germ_eq_regular_image
    {f : ℂ → ℂ} {K : Set ℂ} {p y : ℂ}
    (q : OpenPartialHomeomorph ℂ ℂ) (hp : p ∈ q.source)
    (hqf : (q : ℂ → ℂ) = f)
    (hq : AnalyticOnNhd ℂ q q.source) (hqi : AnalyticOnNhd ℂ q.symm q.target)
    (hpy : f p = y)
    (hK : FunctionTheory.HasRegularAnalyticArcAt K p)
    (himage : FunctionTheory.HasRegularAnalyticArcAt (f '' K) y) :
    ∀ᶠ z in 𝓝 y, z ∈ f '' (K ∩ q.source) ↔ z ∈ f '' K := by
  have hlocal := hasRegularAnalyticArcAt_image_conformal_chart q hp hq hqi hK
  rw [hqf, hpy] at hlocal
  exact regular_analytic_arcs_germ_eq_of_eventually_subset hlocal himage
    (Filter.Eventually.of_forall (fun _ hz => image_mono inter_subset_left hz))

end MCWDClassification
