module
public import DefinitionSections.Foliations
public import MCWDClassification.HarmonicTopologicalConversion
public import MCWDClassification.SurfaceHarmonicCoordinates
public import MCWDClassification.Readable.BehaviorCompatibility
/-! # Harmonic functions on the common pronged-chart neighbourhood

Source: source/MCWD.pdf, singular-foliation preliminaries, with the author's
clarification that harmonicity uses level-set path components on the same
neighbourhood as the pronged chart. The internal holomorphic-potential data
construct these harmonic functions using the existing local even-pronged charts.
No converse or full conformal-chart equivalence is needed by the numbered proofs.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace MCWDClassification AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassificationPalomar.TopologicalImplementation

theorem prongedModelDomain_eq (m : ℕ) :
    prongedModelDomain m = ProngedModels.prongDomain m := rfl

theorem prongedModelLeaf_eq (m : ℕ) (z : ℂ) :
    prongedModelLeaf m z = ProngedModels.prongLeaf m z := rfl

def toSurfaceSingularFoliation {X : Type*} [TopologicalSpace X]
    (C : SingularFoliation X) : TopologicalSingularFoliation X where
  leaf := C.leaf
  point_mem := C.point_mem
  path_connected := C.path_connected
  leaf_eq := C.leaf_eq
  local_model := C.local_model

def fromSurfaceSingularFoliation {X : Type*} [TopologicalSpace X]
    (C : TopologicalSingularFoliation X) : SingularFoliation X where
  leaf := C.leaf
  point_mem := C.point_mem
  path_connected := C.path_connected
  leaf_eq := C.leaf_eq
  local_model := C.local_model

theorem harmonic_pronged_chart_data
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (C : SingularFoliation M) (h : (toSurfaceSingularFoliation C).IsHarmonic) (x : M) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph M ℂ) (q : M → ℂ),
      0 < n ∧ x ∈ e.source ∧ e x = 0 ∧
      e.target = prongedModelDomain (2 * n) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q e.source ∧
      (∀ y ∈ e.source, e '' pathComponentIn (C.leaf y ∩ e.source) y =
        prongedModelLeaf (2 * n) (e y)) ∧
      ∀ y ∈ e.source, pathComponentIn (C.leaf y ∩ e.source) y =
        pathComponentIn ({w | (q w).im = (q y).im} ∩ e.source) y := by
  obtain ⟨V, q, hV, hx, hq, hn, hp⟩ := h x
  obtain ⟨n, e, hn, hxe, he0, het, hes, he⟩ :=
    exists_pronged_chart_for_local_harmonic_levels q V hV hq hn x hx
  have hres (y : M) (hy : y ∈ e.source) :
      pathComponentIn (C.leaf y ∩ e.source) y =
        pathComponentIn ({w | (q w).im = (q y).im} ∩ e.source) y :=
    pathComponentIn_restrict_eq (C.leaf y) {w | (q w).im = (q y).im}
      V e.source y (C.point_mem y) rfl hy hes (hp y (hes hy))
  exact ⟨n, e, q, hn, hxe, he0, het, hq.mono hes,
    (fun y hy => by rw [hres y hy]; exact he y hy), hres⟩

theorem harmonicFoliation_of_potentials
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (C : SingularFoliation M) (h : (toSurfaceSingularFoliation C).IsHarmonic) :
    C.IsHarmonic := by
  intro x
  obtain ⟨n, e, q, hn, hxe, he0, het, hq, he, hp⟩ := harmonic_pronged_chart_data C h x
  refine ⟨2 * n, e, (fun y => (q y).im), by omega, hxe, he0, het, he, ?_, hp⟩
  intro y hy
  exact mharmonicAt_im_of_mdifferentiableOn e.open_source hq hy

theorem planeHarmonicFoliation_of_potentials {U : Opens ℂ} (C : SingularFoliation U)
    (h : (toSurfaceSingularFoliation C).IsHarmonic) : planeHarmonicFoliation C := by
  intro x
  obtain ⟨n, e, q, hn, hxe, he0, het, hq, he, hp⟩ := harmonic_pronged_chart_data C h x
  let p : ℂ → ℂ := AreaDeficit.Surfaces.planeExtension q
  have hpval (y : U) : p y = q y := planeExtension_coe q y
  have hVo : IsOpen (Subtype.val '' e.source) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap e.source e.open_source
  have hdiff : DifferentiableOn ℂ p (Subtype.val '' e.source) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (planeExtension_mdifferentiableAt
      ((hq y hy).mdifferentiableAt (e.open_source.mem_nhds hy))).differentiableWithinAt
  refine ⟨2 * n, e, (fun z => (p z).im), by omega, hxe, he0, het, he, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ((hdiff.analyticOnNhd hVo) y ⟨y, hy, rfl⟩).harmonicAt_im
  · intro y hy
    change pathComponentIn (C.leaf y ∩ e.source) y =
      pathComponentIn ({w : U | (p w).im = (p y).im} ∩ e.source) y
    simpa only [hpval] using hp y hy


theorem fromSurface_isHarmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (C : MCWDClassification.TopologicalSingularFoliation M) (h : C.IsHarmonic) :
    (fromSurfaceSingularFoliation C).IsHarmonic := by
  exact harmonicFoliation_of_potentials _ h

end MCWDClassificationPalomar.TopologicalImplementation
