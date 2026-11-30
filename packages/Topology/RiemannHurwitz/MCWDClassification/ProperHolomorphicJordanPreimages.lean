module
public import MCWDClassification.ProperCircleComponents
public import MCWDClassification.ProperHolomorphicRegularCovering

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The full preimage of a compact regular Jordan curve under an actual
proper open holomorphic plane restriction is a finite disjoint union of
Jordan curves. Both the source set and the curves are subsets of the
original plane domain. This is the geometric boundary-lifting input in
Bolsch's Lemma 4, before the RH and boundary-count arguments. -/
theorem finite_jordan_preimage_of_proper_open_holomorphic
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (K : Set ℂ)
    (hK : TauCeti.IsJordanCurve K) (hKV : K ⊆ V)
    (hreg : ∀ z ∈ U, f z ∈ K → deriv f z ≠ 0) :
    ∃ s : Finset (Set ℂ), (U : Set ℂ) ∩ f ⁻¹' K = ⋃ A ∈ s, A ∧
      (∀ A ∈ s, TauCeti.IsJordanCurve A) ∧
      (∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ s, A ⊆ U := by
  classical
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
    rw [hCK]
    exact hK.isCompact
  have hCJ : TauCeti.IsJordanCurve C :=
    TauCeti.IsJordanCurve.of_image hCc continuous_subtype_val.continuousOn
      Subtype.val_injective.injOn (hCK.symm ▸ hK)
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hCJ
  let X := ↥(g ⁻¹' C)
  have hXc : IsCompact (g ⁻¹' C) := hp.isCompact_preimage hCc
  let : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  let p : X → C := C.restrictPreimage g
  have hpcov : IsCoveringMap p := by
    apply IsCoveringMapOn.isCoveringMap_restrictPreimage
    exact plane_restriction_coveringOn_of_proper_regular U V hm hf hp ho C
      (fun z hz => hreg z z.property hz)
  have hcircle : IsCoveringMap (e ∘ p) := hpcov.homeomorph_comp e
  have hproper : IsProperMap (e ∘ p) := hcircle.continuous.isProperMap
  obtain ⟨s, hJ, hdis, hcover, _⟩ :=
    finite_jordan_decomposition_of_proper_circle_covering (e ∘ p) hcircle hproper
  let j : X → ℂ := fun x => x.val.val
  have hjc : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hji : Injective j := fun x y h => Subtype.ext (Subtype.ext h)
  have hP : j '' (univ : Set X) = (U : Set ℂ) ∩ f ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.val.property, x.property⟩
    · intro hz
      exact ⟨⟨⟨z, hz.1⟩, hz.2⟩, mem_univ _, rfl⟩
  refine ⟨s.image (fun A => j '' A), ?_, ?_, ?_, ?_⟩
  · rw [← hP, ← hcover]
    ext z
    constructor
    · rintro ⟨x, hx, hxz⟩
      obtain ⟨A, hAs, hxA⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨j '' A, Finset.mem_image_of_mem _ hAs, x, hxA, hxz⟩
    · intro hz
      obtain ⟨B, hBt, hzB⟩ := mem_iUnion₂.mp hz
      obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hBt
      obtain ⟨x, hxA, rfl⟩ := hzB
      exact ⟨x, mem_iUnion₂.mpr ⟨A, hAs, hxA⟩, rfl⟩
  · intro A hAt
    obtain ⟨B, hBs, rfl⟩ := Finset.mem_image.mp hAt
    exact (hJ B hBs).image hjc.continuousOn hji.injOn
  · intro A hAt B hBt hAB
    obtain ⟨A', hAs, rfl⟩ := Finset.mem_image.mp hAt
    obtain ⟨B', hBs, rfl⟩ := Finset.mem_image.mp hBt
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hab : b = a := hji he
    have hne : A' ≠ B' := fun h => hAB (congrArg (fun D => j '' D) h)
    exact Set.disjoint_left.mp (hdis A' hAs B' hBs hne) ha (hab ▸ hb)
  · intro A hAt z hz
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAt
    obtain ⟨x, _, rfl⟩ := hz
    exact x.val.property

end MCWDClassification
