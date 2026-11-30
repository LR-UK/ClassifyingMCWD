module
public import MCWDClassification.SurfaceJordanTriangleAttachment

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Recover the same actual geometric boundary-circle family in the
ambient surface from the recorded family in the compact core. This
retains the exact inverse-image labels needed by the finite cap proof. -/
theorem exists_ambient_boundary_family_of_core_family
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ D ∈ K, C ≠ D → Disjoint C D) :
    ∃ J : Finset (Set X),
      (⋃ C ∈ J, C) = frontier S ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) ∧
      ∀ C ∈ K, ∃ E ∈ J, C = (Subtype.val : closure S → X) ⁻¹' E := by
  classical
  let J := K.image (fun C => (Subtype.val : closure S → X) '' C)
  refine ⟨J,?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨E,hE,hxE⟩ : ∃ E ∈ J, x ∈ E := by
        simpa only [mem_iUnion,exists_prop] using hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨y,hy,rfl⟩ := hxE
      have hm : y ∈ ⋃ C ∈ K, C := mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hC,hy⟩⟩
      exact (Set.ext_iff.mp hcover y).mp hm
    · intro hx
      let y : closure S := ⟨x,frontier_subset_closure hx⟩
      have hm : y ∈ ⋃ C ∈ K, C := (Set.ext_iff.mp hcover y).mpr hx
      obtain ⟨C,hC,hy⟩ : ∃ C ∈ K, y ∈ C := by
        simpa only [mem_iUnion,exists_prop] using hm
      exact mem_iUnion.mpr ⟨(Subtype.val : closure S → X) '' C,
        mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨C,hC,rfl⟩,⟨y,hy,rfl⟩⟩⟩
  · intro E hE
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hE
    exact (hJordan C hC).image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  · intro E hE F hF hEF
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hF
    have hCD : C ≠ D := fun h => hEF (congrArg (Set.image (Subtype.val : closure S → X)) h)
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
    have hyz : y = z := Subtype.val_injective (hyx.trans hzx.symm)
    exact Set.disjoint_left.mp (hdis C hC D hD hCD) hy (hyz.symm ▸ hz)
  · intro C hC
    refine ⟨(Subtype.val : closure S → X) '' C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,?_⟩
    exact (preimage_image_eq C Subtype.val_injective).symm

end MCWDClassification
#print axioms MCWDClassification.exists_ambient_boundary_family_of_core_family
