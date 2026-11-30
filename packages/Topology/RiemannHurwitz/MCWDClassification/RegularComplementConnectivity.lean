module
public import MCWDClassification.SphereConnectivity
public import Mathlib.Logic.Embedding.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Inclusion induces a surjection on actual connected components when
every larger-set component meets the smaller set. This is the component
counting step in Beardon's regular-domain monotonicity argument. -/
theorem connectedComponents_card_le_of_component_meets_subset
    {X : Type*} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A)
    (hmeet : ∀ x ∈ A, ∃ y ∈ B, y ∈ connectedComponentIn A x) :
    ENat.card (ConnectedComponents A) ≤ ENat.card (ConnectedComponents B) := by
  let inc : B → A := fun x => ⟨x, hBA x.property⟩
  have hc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hrespect : ∀ x y : B, connectedComponent x = connectedComponent y →
      connectedComponent (inc x) = connectedComponent (inc y) := by
    intro x y hxy
    apply connectedComponent_eq_iff_mem.mpr
    apply hc.image_connectedComponent_subset y
    refine ⟨x, ?_, rfl⟩
    rw [← hxy]
    exact mem_connectedComponent
  let F : ConnectedComponents B → ConnectedComponents A := Quotient.map inc hrespect
  have hs : Surjective F := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hyB, hyC⟩ := hmeet x x.property
    rw [connectedComponentIn_eq_image x.property] at hyC
    obtain ⟨z, hz, hzy⟩ := hyC
    refine ⟨ConnectedComponents.mk ⟨y, hyB⟩, ?_⟩
    change ConnectedComponents.mk (inc ⟨y, hyB⟩) = ConnectedComponents.mk x
    apply ConnectedComponents.coe_eq_coe'.mpr
    have heq : inc ⟨y, hyB⟩ = z := Subtype.ext hzy.symm
    rw [heq]
    exact hz
  exact ENat.card_le_card_of_injective (Function.Embedding.ofSurjective F hs).injective

/-- The actual sphere connectivity of nested regular subdomains is
nondecreasing. Outside-ambient witnesses prevent an old complementary
component from disappearing when the domain is enlarged. -/
theorem sphereConnectivity_le_of_regular_complement_witnesses
    {U V G : Set ℂ} (hUV : U ⊆ V) (hVG : V ⊆ G)
    (hregular : ∀ x ∈ sphereComplement U,
      ∃ y ∈ sphereComplement G, y ∈ connectedComponentIn (sphereComplement U) x) :
    sphereConnectivity U ≤ sphereConnectivity V := by
  have hVU : sphereComplement V ⊆ sphereComplement U :=
    compl_subset_compl.mpr (image_mono hUV)
  have hGV : sphereComplement G ⊆ sphereComplement V :=
    compl_subset_compl.mpr (image_mono hVG)
  apply connectedComponents_card_le_of_component_meets_subset hVU
  intro x hx
  obtain ⟨y, hy, hyC⟩ := hregular x hx
  exact ⟨y, hGV hy, hyC⟩

end MCWDClassification
