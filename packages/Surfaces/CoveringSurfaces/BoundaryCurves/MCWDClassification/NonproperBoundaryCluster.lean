module
public import TauCeti.Topology.ClusterSet
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- In a compact ambient source, failure of properness supplies an actual
boundary cluster point with value in the target interior. A compact
noncompact-preimage witness is used; no boundary extension continuity or
escaping sequence is assumed. This is the topological nonproper step in
Bolsch's mapping alternatives. -/
theorem exists_boundary_cluster_of_not_proper
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (A : TopologicalSpace.Opens X) (B : TopologicalSpace.Opens Y)
    (F : X → Y) (hm : MapsTo F A B)
    (hc : Continuous (fun x : A => F x))
    (hnp : ¬ IsProperMap (hm.restrict F A B)) :
    ∃ a ∈ frontier (A : Set X), ∃ y ∈ (B : Set Y),
      y ∈ TauCeti.clusterSetOn F (A : Set X) a := by
  classical
  let : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
  let g : A → B := hm.restrict F A B
  have hg : Continuous g := hc.subtype_mk _
  have hnot : ¬ ∀ K : Set B, IsCompact K → IsCompact (g ⁻¹' K) := by
    intro hall
    exact hnp (isProperMap_iff_isCompact_preimage.mpr ⟨hg, hall⟩)
  push Not at hnot
  obtain ⟨K, hK, hQnot⟩ := hnot
  let Q := (Subtype.val : A → X) '' (g ⁻¹' K)
  let L := (Subtype.val : B → Y) '' K
  have hL : IsCompact L := hK.image continuous_subtype_val
  have hQA : Q ⊆ (A : Set X) := by
    rintro x ⟨u, _, rfl⟩
    exact u.property
  have hQL : MapsTo F Q L := by
    rintro x ⟨u, hu, rfl⟩
    exact ⟨g u, hu, rfl⟩
  have hF : ContinuousOn F (A : Set X) := continuousOn_iff_continuous_domRestrict.mpr hc
  have hQnc : ¬ IsCompact Q := by
    intro hQ
    exact hQnot (Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hQ)
  have hescape : ¬ closure Q ⊆ (A : Set X) := by
    intro hclA
    apply hQnc
    apply IsClosed.isCompact
    apply isClosed_of_closure_subset
    intro x hx
    have hxA : x ∈ (A : Set X) := hclA hx
    have hFxL : F x ∈ L := by
      have hfQ : ContinuousWithinAt F Q x := (hF x hxA).mono hQA
      exact hL.isClosed.closure_subset (hfQ.mem_closure hx hQL)
    obtain ⟨y, hyK, hyF⟩ := hFxL
    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
    change g ⟨x, hxA⟩ ∈ K
    have heq : g ⟨x, hxA⟩ = y := Subtype.ext hyF.symm
    exact heq.symm ▸ hyK
  obtain ⟨a, haQ, haA⟩ := not_subset.mp hescape
  have haF : a ∈ frontier (A : Set X) :=
    ⟨closure_mono hQA haQ, fun h => haA (interior_subset h)⟩
  obtain ⟨y, hy⟩ := TauCeti.clusterSetOn_nonempty hL hQL haQ
  have hyL : y ∈ L := (closure_minimal hQL.image_subset hL.isClosed)
    (TauCeti.clusterSetOn_subset_closure_image hy)
  have hyB : y ∈ (B : Set Y) := by
    obtain ⟨v, _, rfl⟩ := hyL
    exact v.property
  exact ⟨a, haF, y, hyB, TauCeti.clusterSetOn_mono hQA hy⟩

end MCWDClassification
