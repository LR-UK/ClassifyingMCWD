module
public import MCWDClassification.MeromorphicBoundaryClusters
public import MCWDClassification.MeromorphicProperConnectivity
public import MCWDClassification.MeromorphicSphericalDensity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The finite-plane closure identity for preimages of compact target
pieces inside ACTUAL Fatou components. Properness is NOT required: the
proved finite spherical boundary condition rules out finite source-boundary
limits, and openness proves the reverse inclusion. No compactness of the
full source preimage is asserted. -/
theorem forwardComponent_compact_target_preimage_closure
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) :
    closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) =
      (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' closure Ω := by
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n + 1)
  let W := (U : Set ℂ) ∩ f.representative ⁻¹' Ω
  let F := FunctionTheory.meromorphicSphereValue f.representative
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hmap : MapsTo F W (((↑) : ℂ → OnePoint ℂ) '' closure Ω) := by
    intro w hw
    change FunctionTheory.meromorphicSphereValue f.representative w ∈
      ((↑) : ℂ → OnePoint ℂ) '' closure Ω
    rw [FunctionTheory.meromorphicSphereValue_of_analytic (hUreg hw.1)]
    exact ⟨f.representative w, subset_closure hw.2, rfl⟩
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure Ω) :=
    (hΩk.image OnePoint.continuous_coe).isClosed
  have hclmap : MapsTo F (closure W) (((↑) : ℂ → OnePoint ℂ) '' closure Ω) := by
    have h := hmap.closure_of_continuousOn
      (FunctionTheory.continuous_meromorphicSphereValue f.normal).continuousOn
    simpa only [hclosed.closure_eq] using h
  apply Subset.antisymm
  · intro b hb
    have hbUcl : b ∈ closure (U : Set ℂ) := closure_mono inter_subset_left hb
    have hbF : F b ∈ ((↑) : ℂ → OnePoint ℂ) '' closure Ω := hclmap hb
    have hbU : b ∈ (U : Set ℂ) := by
      by_contra hbnot
      have hbfront : b ∈ frontier (U : Set ℂ) :=
        ⟨hbUcl, fun h => hbnot (interior_subset h)⟩
      have hfront := f.forwardComponent_frontier_sphereValue hn hz n hbfront
      have hbV : F b ∈ interior (((↑) : ℂ → OnePoint ℂ) '' (V : Set ℂ)) := by
        rw [(OnePoint.isOpen_image_coe.mpr V.isOpen).interior_eq]
        exact image_mono hΩV hbF
      exact hfront.2 hbV
    refine ⟨hbU, ?_⟩
    change FunctionTheory.meromorphicSphereValue f.representative b ∈
      ((↑) : ℂ → OnePoint ℂ) '' closure Ω at hbF
    rw [FunctionTheory.meromorphicSphereValue_of_analytic (hUreg hbU)] at hbF
    obtain ⟨v, hv, heq⟩ := hbF
    change f.representative b ∈ closure Ω
    exact OnePoint.coe_injective heq ▸ hv
  · intro b hb
    let g := f.forwardComponentMap hn hz n
    let T : Set V := (Subtype.val : V → ℂ) ⁻¹' Ω
    let Q : Set U := g ⁻¹' T
    have hQW : (Subtype.val : U → ℂ) '' Q = W := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · intro hw
        exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
    let x : U := ⟨b, hb.1⟩
    have hy : g x ∈ closure T :=
      V.isOpen.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage hb.2
    have hx : x ∈ closure Q :=
      (f.forwardComponentMap_isOpenMap hn hz n).preimage_closure_subset_closure_preimage hy
    have hbcl : b ∈ closure ((Subtype.val : U → ℂ) '' Q) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩
    rw [hQW] at hbcl
    exact hbcl

/-- Every bounded closed truncation of the actual preimage closure is an
actual compact subset of the regular source. This supplies local compact
regions for the nonproper length/area argument without asserting finite
TOTAL area or a relatively compact full preimage. -/
theorem forwardComponent_compact_target_bounded_closure_regular
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (R : ℝ) :
    let K := closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      Metric.closedBall (0 : ℂ) R
    IsCompact K ∧ K ⊆ f.regularSet := by
  refine ⟨(isCompact_closedBall _ _).inter_left isClosed_closure, ?_⟩
  intro w hw
  have hcl := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hwU : w ∈ (f.forwardComponent z n : Set ℂ) := (hcl ▸ hw.1).1
  exact f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hwU) 0

/-- Finite spherical area on each actual bounded preimage truncation used
in the nonproper proof. The full source may still have infinite total area. -/
theorem forwardComponent_compact_target_truncation_spherical_area_integrable
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (R : ℝ) :
    MeasureTheory.IntegrableOn (fun w => (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w) ^ 2)
      (closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
        Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨hK, hKU⟩ := f.forwardComponent_compact_target_bounded_closure_regular hn hz n Ω hΩk hΩV R
  exact f.integrableOn_sphericalDeriv_sq_compact_regular
    ⟨f.regularSet, f.isOpen_regularSet⟩ (Subset.rfl) hK hKU

end WanderingDynamics.PlaneMeromorphicMap
