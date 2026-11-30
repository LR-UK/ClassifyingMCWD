module
public import MCWDClassification.SphereConnectivity
public import MCWDClassification.CompactComponentBoundary
public import EremenkosConjecture.PlaneSimpleConnectivity
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
open Set Function Topology Bornology Metric
open scoped OnePoint
noncomputable section
namespace MCWDClassification

/-- If an open plane set has connected sphere complement, no component
of its plane complement is bounded. Deleting infinity from the compact
continuum is handled by boundary bumping, without a local-connectedness
assumption on the boundary. -/
theorem noBoundedComplementComponents_of_sphereConnectivity_eq_one
    {U : Set ℂ} (hU : IsOpen U) (hc : sphereConnectivity U = 1) :
    ComplexApproximation.NoBoundedComplementComponents U := by
  let S : Set (OnePoint ℂ) := sphereComplement U
  have hSc : IsClosed S := (OnePoint.isOpen_image_coe.mpr hU).isClosed_compl
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc.isCompact
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp ((sphereConnectivity_eq_one U).mp hc)
  have hm : MapsTo ((↑) : ℂ → OnePoint ℂ) Uᶜ S := by
    intro z hz
    change (z : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' U
    simpa only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_compl_iff] using hz
  let f : ↥(Uᶜ) → S := hm.restrict ((↑) : ℂ → OnePoint ℂ) Uᶜ S
  have hrange : range f = (Subtype.val : S → OnePoint ℂ) ⁻¹' range ((↑) : ℂ → OnePoint ℂ) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, rfl⟩
    · rintro ⟨z, hz⟩
      have hzU : z ∉ U := by
        intro hzu
        exact y.property ⟨z, hzu, hz⟩
      exact ⟨⟨z, hzU⟩, Subtype.ext hz⟩
  have hf : IsOpenEmbedding f := {
    toIsEmbedding := OnePoint.isOpenEmbedding_coe.isEmbedding.restrict hm
    isOpen_range := hrange ▸ OnePoint.isOpen_range_coe.preimage continuous_subtype_val }
  have hproper : range f ≠ univ := by
    intro he
    have hi : (⟨∞, infinity_mem_sphereComplement U⟩ : S) ∈ range f :=
      he.symm ▸ mem_univ _
    obtain ⟨z, hz⟩ := hi
    exact OnePoint.coe_ne_infty _ (congrArg Subtype.val hz)
  intro z hz hb
  have hclosed : IsClosed (connectedComponentIn Uᶜ z) := by
    rw [connectedComponentIn_eq_image hz]
    exact hU.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hcompact : IsCompact (connectedComponentIn Uᶜ z) :=
    isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hb⟩
  have hcc : IsCompact (connectedComponent (⟨z, hz⟩ : ↥(Uᶜ))) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [← connectedComponentIn_eq_image hz]
  exact not_isCompact_component_of_openEmbedding f hf hproper ⟨z, hz⟩ hcc

/-- The sphere-connectivity-one hypothesis gives topological simple
connectivity for an actual open connected plane domain. The planar
Jordan/Schoenflies criterion is reused from Eremenko's Conjecture. -/
theorem isSimplyConnected_of_sphereConnectivity_eq_one
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hc : sphereConnectivity U = 1) :
    IsSimplyConnected U :=
  EremenkosConjecture.isSimplyConnected_of_noBoundedComplementComponents hU hUc
    (noBoundedComplementComponents_of_sphereConnectivity_eq_one hU hc)

end MCWDClassification
