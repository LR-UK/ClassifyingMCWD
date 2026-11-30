module
public import MCWDClassification.FiniteCircleCovering
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- A covering of the circle is locally connected, by its already checked
real charts and Mathlib's local connectedness theorem for charted spaces. -/
theorem locallyConnectedSpace_of_circle_covering
    {X : Type*} [TopologicalSpace X] (p : X → Circle) (hc : IsCoveringMap p) :
    LocallyConnectedSpace X := by
  choose e he using real_charts_of_circle_covering p hc
  let : ChartedSpace ℝ X := {
    atlas := univ
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun _ => mem_univ _ }
  exact ChartedSpace.locallyConnectedSpace ℝ X

/-- Every connected component of a proper covering of a circle is an
actual Jordan curve. Restriction to the component is still a proper local
homeomorphism and therefore a covering; the existing circle classification
then identifies the whole component, rather than just a subcurve. -/
theorem isJordanCurve_component_of_proper_circle_covering
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : X → Circle) (hc : IsCoveringMap p) (hp : IsProperMap p) (a : X) :
    TauCeti.IsJordanCurve (connectedComponent a) := by
  let := locallyConnectedSpace_of_circle_covering p hc
  let A : Set X := connectedComponent a
  let q : A → Circle := fun x => p x.val
  let : Nonempty A := ⟨⟨a, mem_connectedComponent⟩⟩
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponent
  have hq : IsProperMap q := hp.restrict isClosed_connectedComponent
  have hlocal : IsLocalHomeomorph q := hc.isLocalHomeomorph.comp
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcov : IsCoveringMap q := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply hq.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro y _
      exact finite_fibres_of_proper_localHomeomorph q hq hlocal y
    · simpa only [preimage_univ] using hlocal.isLocalHomeomorphOn
  have hj := jordan_univ_of_proper_circle_covering q hcov hq
  have him := hj.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using him

/-- The whole source of a proper circle covering is a finite disjoint
union of Jordan curves, with exactly one curve per connected component.
The compactness and finite-component conclusions are proved from the
covering, not supplied as extra geometric hypotheses. -/
theorem finite_jordan_decomposition_of_proper_circle_covering
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : X → Circle) (hc : IsCoveringMap p) (hp : IsProperMap p) :
    ∃ s : Finset (Set X), (∀ A ∈ s, TauCeti.IsJordanCurve A) ∧
      (∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B) ∧
      (⋃ A ∈ s, A) = univ ∧ s.card = Nat.card (ConnectedComponents X) := by
  classical
  let := locallyConnectedSpace_of_circle_covering p hc
  have hcompact : IsCompact (univ : Set X) := by
    simpa only [preimage_univ] using hp.isCompact_preimage (isCompact_univ : IsCompact (univ : Set Circle))
  let : CompactSpace X := ⟨hcompact⟩
  let := Fintype.ofFinite (ConnectedComponents X)
  let C : ConnectedComponents X → Set X := fun c => {x | ConnectedComponents.mk x = c}
  have hnonempty (c : ConnectedComponents X) : (C c).Nonempty := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x, rfl⟩
  have hinj : Injective C := by
    intro c d hcd
    obtain ⟨x, hx⟩ := hnonempty c
    have hxd : x ∈ C d := hcd ▸ hx
    exact hx.symm.trans hxd
  have hJordan (c : ConnectedComponents X) : TauCeti.IsJordanCurve (C c) := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    have heq : C (ConnectedComponents.mk a) = connectedComponent a := by
      ext x
      exact ConnectedComponents.coe_eq_coe'
    rw [heq]
    exact isJordanCurve_component_of_proper_circle_covering p hc hp a
  refine ⟨Finset.univ.image C, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
    exact hJordan c
  · intro A hA B hB hAB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hB
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hAB (congrArg C (hx.symm.trans hy))
  · ext x
    simp [C]
  · rw [Finset.card_image_of_injective _ hinj]
    simp [Nat.card_eq_fintype_card]

end MCWDClassification
