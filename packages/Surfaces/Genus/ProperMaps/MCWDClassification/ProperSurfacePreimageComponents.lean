module
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The relative-component frontier argument used in the existing planar
proper-map proof, stated for locally connected spaces. -/
theorem frontier_open_component_subset_compl
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U) :
    frontier (connectedComponentIn U z) ⊆ Uᶜ := by
  intro x hx hxU
  have hx' : (⟨x, hxU⟩ : U) ∈ closure (connectedComponent (⟨z, hz⟩ : U)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    simpa only [Set.mem_preimage, connectedComponentIn_eq_image hz] using hx.1
  rw [isClosed_connectedComponent.closure_eq] at hx'
  have hxc : x ∈ connectedComponentIn U z := by
    rw [connectedComponentIn_eq_image hz]
    exact ⟨⟨x, hxU⟩, hx', rfl⟩
  exact hx.2 ((hU.connectedComponentIn).interior_eq.symm ▸ hxc)

/-- Components over a relatively compact target neighbourhood have compact
closures and map their frontiers to the target frontier. This is the
topological part of the author's finite-target-subsurface reduction. -/
theorem proper_preimage_component_closure_properties
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyConnectedSpace X] (f : X → Y) (hp : IsProperMap f)
    (Ω : Set Y) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {a : X} (ha : a ∈ f ⁻¹' Ω) :
    let A := connectedComponentIn (f ⁻¹' Ω) a
    IsOpen A ∧ IsConnected A ∧ IsCompact (closure A) ∧
      MapsTo f (frontier A) (frontier Ω) := by
  let W := f ⁻¹' Ω
  let P := f ⁻¹' closure Ω
  let A := connectedComponentIn W a
  have hPc : IsCompact P := hp.isCompact_preimage hΩc
  have hWo : IsOpen W := hΩ.preimage hp.continuous
  have hAP : A ⊆ P := fun x hx => subset_closure (connectedComponentIn_subset W a hx)
  have hclAP : closure A ⊆ P := closure_minimal hAP hPc.isClosed
  refine ⟨hWo.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr ha,
    hPc.of_isClosed_subset isClosed_closure hclAP, ?_⟩
  intro x hx
  have hxP : x ∈ P := hclAP (frontier_subset_closure hx)
  have hxnot : x ∉ W := frontier_open_component_subset_compl hWo ha hx
  change f x ∈ closure Ω ∧ f x ∉ interior Ω
  rw [hΩ.interior_eq]
  exact ⟨hxP, hxnot⟩

/-- Each full-preimage component maps onto a connected relatively compact
target neighbourhood. This generalizes the existing plane-domain proof
without using any genus or planarity hypothesis. -/
theorem proper_open_preimage_component_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyConnectedSpace X]
    (f : X → Y) (hp : IsProperMap f) (ho : IsOpenMap f)
    (Ω : Set Y) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hΩc : IsCompact (closure Ω)) {a : X} (ha : a ∈ f ⁻¹' Ω) :
    f '' connectedComponentIn (f ⁻¹' Ω) a = Ω := by
  let W := f ⁻¹' Ω
  let A := connectedComponentIn W a
  obtain ⟨hAo, _, hAk, hmapF⟩ :=
    proper_preimage_component_closure_properties f hp Ω hΩ hΩc ha
  have hAΩ : MapsTo f A Ω := connectedComponentIn_subset W a
  have hImOpen : IsOpen (f '' A) := ho _ hAo
  have hFcompact : IsCompact (f '' closure A) := hAk.image hp.continuous
  have hImClosed : f '' A = Ω ∩ f '' closure A := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨hAΩ hx, x, subset_closure hx, rfl⟩
    · rintro y ⟨hyΩ, x, hx, rfl⟩
      by_cases hxA : x ∈ A
      · exact ⟨x, hxA, rfl⟩
      · have hxF : x ∈ frontier A := ⟨hx, fun hxi => hxA (interior_subset hxi)⟩
        exact False.elim ((hmapF hxF).2 (hΩ.interior_eq.symm ▸ hyΩ))
  have hOtherOpen : IsOpen (Ω \ f '' closure A) := hΩ.sdiff hFcompact.isClosed
  have hdis : Disjoint (f '' A) (Ω \ f '' closure A) := by
    apply disjoint_left.mpr
    intro y hy hyOther
    exact hyOther.2 ((hImClosed.subset hy).2)
  have hcover : Ω ⊆ f '' A ∪ (Ω \ f '' closure A) := by
    intro y hy
    by_cases hyF : y ∈ f '' closure A
    · exact Or.inl (hImClosed.symm ▸ ⟨hy, hyF⟩)
    · exact Or.inr ⟨hy, hyF⟩
  have hne : (Ω ∩ f '' A).Nonempty :=
    ⟨f a, ha, a, mem_connectedComponentIn ha, rfl⟩
  exact hAΩ.image_subset.antisymm
    (hΩconn.isPreconnected.subset_left_of_subset_union hImOpen hOtherOpen hdis hcover hne)

/-- A finite fibre meets every preimage component. Thus the finite-target
restriction has finitely many source components before any RH calculation. -/
theorem finite_components_of_proper_open_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyConnectedSpace X]
    (f : X → Y) (hp : IsProperMap f) (ho : IsOpenMap f)
    (Ω : Set Y) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hΩc : IsCompact (closure Ω)) (y : Y) (hy : y ∈ Ω)
    (hfinite : (f ⁻¹' {y}).Finite) :
    Finite (ConnectedComponents ↥(f ⁻¹' Ω)) ∧
      Nat.card (ConnectedComponents ↥(f ⁻¹' Ω)) ≤ Nat.card ↥(f ⁻¹' {y}) := by
  classical
  let W := f ⁻¹' Ω
  let E := ↥W
  let := hfinite.fintype
  have bmem (b : ↥(f ⁻¹' {y})) : (b : X) ∈ W := by
    change f b.val ∈ Ω
    have he : f b.val = y := b.property
    rw [he]
    exact hy
  let q : ↥(f ⁻¹' {y}) → ConnectedComponents E :=
    fun b => ConnectedComponents.mk ⟨b.val, bmem b⟩
  have hq : Surjective q := by
    intro c
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    have himg := proper_open_preimage_component_image f hp ho Ω hΩ hΩconn hΩc a.property
    have hyim : y ∈ f '' connectedComponentIn W a.val := by
      rw [himg]
      exact hy
    obtain ⟨b, hb, hby⟩ := hyim
    have hbW : b ∈ W := connectedComponentIn_subset W a.val hb
    refine ⟨⟨b, hby⟩, ?_⟩
    change ConnectedComponents.mk (⟨b, hbW⟩ : E) = ConnectedComponents.mk a
    apply ConnectedComponents.coe_eq_coe'.mpr
    rw [connectedComponentIn_eq_image a.property] at hb
    obtain ⟨b', hb', hval⟩ := hb
    have he : b' = (⟨b, hbW⟩ : E) := Subtype.ext hval
    simpa only [he] using hb'
  exact ⟨Finite.of_surjective q hq, Nat.card_le_card_of_surjective q hq⟩

#print axioms frontier_open_component_subset_compl
#print axioms proper_preimage_component_closure_properties
#print axioms proper_open_preimage_component_image
#print axioms finite_components_of_proper_open_preimage
end MCWDClassification
