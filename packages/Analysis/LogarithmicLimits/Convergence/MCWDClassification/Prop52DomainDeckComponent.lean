module
public import MCWDClassification.Prop52ActualCoordinateUniversalCover
public import Mathlib.Topology.Homeomorph.Lemmas

/-! A returning covering deck map preserves the same based component.
This is ordinary connected-component transport on the actual open domain. -/
@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A homeomorphism of an open domain preserving an ambient subset also
preserves its based component once the base point returns to that component. -/
theorem prop52_domain_homeomorph_component_invariant
    (U : TopologicalSpace.Opens ℂ) (S : Set ℂ) (hSU : S ⊆ U)
    (a : U) (ha : (a : ℂ) ∈ S) (h : U ≃ₜ U)
    (hS : ∀ x : U, (h x : ℂ) ∈ S ↔ (x : ℂ) ∈ S)
    (hret : (h a : ℂ) ∈ connectedComponentIn S a) :
    (∀ x : U, (x : ℂ) ∈ connectedComponentIn S a →
      (h x : ℂ) ∈ connectedComponentIn S a) ∧
    (∀ x : U, (x : ℂ) ∈ connectedComponentIn S a →
      (h.symm x : ℂ) ∈ connectedComponentIn S a) := by
  let T := connectedComponentIn S (a : ℂ)
  let : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  let f : T → ℂ := fun x => h ⟨x,hSU (connectedComponentIn_subset S a x.2)⟩
  let g : T → ℂ := fun x => h.symm ⟨x,hSU (connectedComponentIn_subset S a x.2)⟩
  have hf : Continuous f := continuous_subtype_val.comp (h.continuous.comp
    (continuous_subtype_val.subtype_mk _))
  have hg : Continuous g := continuous_subtype_val.comp (h.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))
  have hfs : f '' (univ : Set T) ⊆ S := by
    rintro y ⟨x,_,rfl⟩
    exact (hS _).mpr (connectedComponentIn_subset S a x.2)
  have hgs : g '' (univ : Set T) ⊆ S := by
    rintro y ⟨x,_,rfl⟩
    exact (hS (h.symm ⟨x,hSU (connectedComponentIn_subset S a x.2)⟩)).mp
      (by simpa only [Homeomorph.apply_symm_apply] using connectedComponentIn_subset S a x.2)
  have hfi : f '' (univ : Set T) ⊆ T := by
    have hmem : (h a : ℂ) ∈ f '' (univ : Set T) :=
      ⟨⟨a,mem_connectedComponentIn ha⟩,mem_univ _,rfl⟩
    have hh := (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponentIn hmem hfs
    rw [← connectedComponentIn_eq hret] at hh
    exact hh
  have hgi : g '' (univ : Set T) ⊆ T := by
    have hmem : (a : ℂ) ∈ g '' (univ : Set T) := by
      refine ⟨⟨h a,hret⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (h.symm_apply_apply a)
    exact (isPreconnected_univ.image g hg.continuousOn).subset_connectedComponentIn hmem hgs
  constructor
  · intro x hx
    exact hfi ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  · intro x hx
    exact hgi ⟨⟨x,hx⟩,mem_univ _,rfl⟩

end MCWDClassification
