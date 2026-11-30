module
public import MCWDClassification.ConnectedClosedUnionComponents
public import Mathlib.Topology.Maps.Basic

@[expose] public section
open Set Function
namespace MCWDClassification

/-- An isolated compact complementary component stays an entire component
after an open embedding into a larger Hausdorff space. In particular adding
the point at infinity cannot merge a compact isolated hole with any other
complementary component. -/
theorem connectedComponentIn_compl_image_of_isolated_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) {U A : Set X}
    (hA : IsCompact A) (hc : IsPreconnected A) (hAU : Disjoint A U)
    (hfill : IsOpen (U ∪ A)) {a : X} (ha : a ∈ A) :
    connectedComponentIn (f '' U)ᶜ (f a) = f '' A := by
  let B := (f '' (U ∪ A))ᶜ
  have hAc : IsClosed (f '' A) := (hA.image hf.continuous).isClosed
  have hBc : IsClosed B := (hf.isOpenMap _ hfill).isClosed_compl
  have hAi : Disjoint (f '' A) (f '' U) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    exact disjoint_left.mp hAU hx (hf.injective hzx ▸ hz)
  have hd : Disjoint (f '' A) B := disjoint_left.mpr (by
    intro y hyA hyB
    exact hyB (by rw [image_union]; exact Or.inr hyA))
  have heq : (f '' U)ᶜ = f '' A ∪ B := by
    ext y
    have hya : y ∈ f '' A → y ∉ f '' U := fun h => disjoint_left.mp hAi h
    simp only [mem_compl_iff, mem_union, B, image_union]
    tauto
  rw [heq]
  exact connectedComponentIn_union_disjoint_closed hAc hBc hd
    (hc.image f hf.continuous.continuousOn) (mem_image_of_mem f ha)

end MCWDClassification
