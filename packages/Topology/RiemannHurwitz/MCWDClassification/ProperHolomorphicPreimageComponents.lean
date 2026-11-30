module
public import MCWDClassification.ProperHolomorphicRegularCovering
public import ComplexApproximation.Topology.Nonseparation

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Properness gives compact full plane preimages of compact target sets
contained in the specified target domain. The actual domain restriction
is used; points outside the source domain are not added. -/
theorem compact_plane_preimage_of_proper_restriction
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hp : IsProperMap (hm.restrict f U V)) (K : Set ℂ)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    IsCompact ((U : Set ℂ) ∩ f ⁻¹' K) := by
  let g : U → V := hm.restrict f U V
  let C : Set V := (Subtype.val : V → ℂ) ⁻¹' K
  have hCK : (Subtype.val : V → ℂ) '' C = K := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hKV hz⟩, hz, rfl⟩
  have hCc : IsCompact C := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [hCK]
  have heq : (Subtype.val : U → ℂ) '' (g ⁻¹' C) = (U : Set ℂ) ∩ f ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  rw [← heq]
  exact (hp.isCompact_preimage hCc).image continuous_subtype_val

/-- Every component over a relatively compact target subdomain is an
actual relatively compact plane domain, and its boundary maps into the
specified target boundary. This proves Bolsch's boundary-mapping condition
(3.14) for the actual preimage components, without assuming it as a field. -/
theorem proper_holomorphic_preimage_component_properties
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ V) {a : ℂ} (ha : a ∈ (U : Set ℂ) ∩ f ⁻¹' Ω) :
    let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
    IsOpen A ∧ IsConnected A ∧ IsCompact (closure A) ∧ closure A ⊆ U ∧
      MapsTo f (frontier A) (frontier Ω) := by
  let g : U → V := hm.restrict f U V
  let W : Set ℂ := (U : Set ℂ) ∩ f ⁻¹' Ω
  let P : Set ℂ := (U : Set ℂ) ∩ f ⁻¹' closure Ω
  let A := connectedComponentIn W a
  have hPc : IsCompact P := compact_plane_preimage_of_proper_restriction U V hm hp
    (closure Ω) hΩc hΩV
  have hWo : IsOpen W := by
    let Q : Set U := g ⁻¹' ((Subtype.val : V → ℂ) ⁻¹' Ω)
    have hQo : IsOpen Q := (hΩ.preimage continuous_subtype_val).preimage
      (plane_restriction_mdifferentiable U V hm hf).continuous
    have hQW : (Subtype.val : U → ℂ) '' Q = W := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · intro hz
        exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
    rw [← hQW]
    exact U.isOpen.isOpenMap_subtype_val Q hQo
  have hAP : A ⊆ P := fun z hz =>
    ⟨(connectedComponentIn_subset W a hz).1,
      subset_closure (connectedComponentIn_subset W a hz).2⟩
  have hclAP : closure A ⊆ P := closure_minimal hAP hPc.isClosed
  refine ⟨hWo.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr ha,
    hPc.of_isClosed_subset isClosed_closure hclAP, hclAP.trans inter_subset_left, ?_⟩
  intro z hz
  have hzP : z ∈ P := hclAP (frontier_subset_closure hz)
  have hznot : z ∉ W := ComplexApproximation.frontier_component_subset_compl hWo ha hz
  have hfn : f z ∉ Ω := fun h => hznot ⟨hzP.1, h⟩
  change f z ∈ closure Ω ∧ f z ∉ interior Ω
  rw [hΩ.interior_eq]
  exact ⟨hzP.2, hfn⟩

end MCWDClassification
