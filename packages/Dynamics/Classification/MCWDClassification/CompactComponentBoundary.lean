module
public import Mathlib.Topology.Separation.Regular

@[expose] public section
open Set Filter Topology Function
noncomputable section
namespace MCWDClassification

/-- In a compact Hausdorff space, an open neighbourhood of a connected
component contains a clopen neighbourhood of that component's base point.
The proof reuses Mathlib's component/quasicomponent equality and compactness. -/
theorem exists_isClopen_between_component_and_open
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {U : Set X} (hU : IsOpen U) (hsub : connectedComponent x ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  classical
  have hd : Disjoint Uᶜ (⋂ A : {A : Set X // IsClopen A ∧ x ∈ A}, A.val) := by
    rw [← connectedComponent_eq_iInter_isClopen x]
    exact disjoint_compl_left.mono_right hsub
  obtain ⟨s, hs⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun A : {A : Set X // IsClopen A ∧ x ∈ A} => A.val)
    (fun A => A.property.1.isClosed) hd
  let W : Set X := ⋂ A ∈ s, A.val
  refine ⟨W, isClopen_biInter_finset (fun A _ => A.property.1),
    mem_iInter₂.mpr (fun A _ => A.property.2), ?_⟩
  intro y hy
  by_contra hyU
  exact Set.disjoint_left.mp hs hyU hy

/-- Boundary bumping in the form needed for the point at infinity:
a component of a proper open subset of a connected compact Hausdorff
space cannot itself be compact. No local connectedness is assumed. -/
theorem not_isCompact_componentIn_proper_open
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {S : Set X} (hS : IsOpen S) (hne : S ≠ univ)
    {x : X} (hx : x ∈ S) : ¬ IsCompact (connectedComponentIn S x) := by
  intro hC
  have hCS : connectedComponentIn S x ⊆ S := connectedComponentIn_subset _ _
  obtain ⟨N, hNo, hCN, hNS⟩ := hC.exists_isOpen_closure_subset
    (hS.mem_nhdsSet.mpr hCS)
  let K : Set X := closure N
  let xK : K := ⟨x, subset_closure (hCN (mem_connectedComponentIn hx))⟩
  have hcomponent : connectedComponent xK ⊆ (Subtype.val : K → X) ⁻¹' N := by
    have hp : IsPreconnected ((Subtype.val : K → X) '' connectedComponent xK) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hi : (Subtype.val : K → X) '' connectedComponent xK ⊆
        connectedComponentIn S x :=
      hp.subset_connectedComponentIn ⟨xK, mem_connectedComponent, rfl⟩
        (by rintro _ ⟨y, _, rfl⟩; exact hNS y.property)
    intro y hy
    exact hCN (hi ⟨y, hy, rfl⟩)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact K from isClosed_closure.isCompact)
  obtain ⟨W, hW, hxW, hWN⟩ := exists_isClopen_between_component_and_open xK
    (hNo.preimage continuous_subtype_val) hcomponent
  let A : Set X := (Subtype.val : K → X) '' W
  have hAc : IsClosed A := (hW.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hW.isOpen
  have hAeq : A = N ∩ O := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hWN hz, by rw [← hOW] at hz; exact hz⟩
    · intro hy
      refine ⟨⟨y, subset_closure hy.1⟩, ?_, rfl⟩
      rw [← hOW]
      exact hy.2
  have hAo : IsOpen A := hAeq ▸ hNo.inter hOo
  have hAall : A = univ := (show IsClopen A from ⟨hAc, hAo⟩).eq_univ
    ⟨x, ⟨xK, hxW, rfl⟩⟩
  apply hne
  apply eq_univ_of_univ_subset
  rw [← hAall]
  rintro _ ⟨z, hz, rfl⟩
  exact hNS z.property

/-- Components of an open embedded proper subspace of a compact continuum
are noncompact. This form applies directly to deleting infinity from a
connected sphere complement. -/
theorem not_isCompact_component_of_openEmbedding
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (f : A → X) (hf : IsOpenEmbedding f) (hne : range f ≠ univ) (a : A) :
    ¬ IsCompact (connectedComponent a) := by
  intro ha
  let C : Set X := connectedComponentIn (range f) (f a)
  have hCa : f a ∈ C := mem_connectedComponentIn (mem_range_self a)
  have hCr : C ⊆ range f := connectedComponentIn_subset _ _
  have hp : IsPreconnected (f ⁻¹' C) := by
    apply hf.isEmbedding.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset hCr]
    exact isPreconnected_connectedComponentIn
  have hpre : f ⁻¹' C ⊆ connectedComponent a := hp.subset_connectedComponent hCa
  have him : f '' connectedComponent a = C := by
    apply Subset.antisymm
    · have hi : IsPreconnected (f '' connectedComponent a) :=
        isPreconnected_connectedComponent.image f hf.continuous.continuousOn
      exact hi.subset_connectedComponentIn ⟨a, mem_connectedComponent, rfl⟩
        (image_subset_range _ _)
    · intro y hy
      obtain ⟨b, rfl⟩ := hCr hy
      exact ⟨b, hpre hy, rfl⟩
  apply not_isCompact_componentIn_proper_open hf.isOpen_range hne (mem_range_self a)
  change IsCompact C
  rw [← him]
  exact ha.image hf.continuous

end MCWDClassification
