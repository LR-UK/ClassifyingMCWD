module
public import MCWDClassification.JordanSphereExterior
public import MCWDClassification.RegularJordanHoleFilling
public import MCWDClassification.RegularComplementConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification

/-- Actual outside-domain witnesses for the complementary sphere
components of a finite Jordan-hole region. The outer witness is infinity;
each retained inner region contributes its specified plane witness. -/
theorem sphereComplement_regular_of_jordan_hole_witnesses
    (e : Plane ≃ₜ ℂ) {D G : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t, TauCeti.IsJordanCurve C)
    (hw : ∀ C ∈ t, ∃ a ∈ C ∪ inside C, a ∉ G) :
    let R := inside D \ ⋃ C ∈ t, C ∪ inside C
    ∀ x ∈ sphereComplement (e '' R), ∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' R)) x := by
  classical
  let R := inside D \ ⋃ C ∈ t, C ∪ inside C
  let I := ↥(t : Set (Set Plane))
  let B : I → Set Plane := fun i => i.val ∪ inside i.val
  let A : Option I → Set (OnePoint ℂ) := fun j => match j with
    | none => sphereComplement (e '' inside D)
    | some i => ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
  have hconn (j : Option I) : IsConnected (A j) := by
    cases j with
    | none => exact (sphereComplement_jordan_inside_closed_connected e hD).2
    | some i =>
      have hBi : IsConnected (B i) := by
        rw [show B i = closure (inside i.val) from (closure_jordan_inside (hJ i.val i.property)).symm]
        exact (jordan_curve_isSeparating (hJ i.val i.property)).isConnected_inside.closure
      exact (hBi.image e e.continuous.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hBUnion : (⋃ i : I, B i) = ⋃ C ∈ t, C ∪ inside C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    · intro hx
      obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, hxC⟩
  have hRI : R = inside D \ ⋃ i : I, B i := by rw [hBUnion]
  have hUnion : sphereComplement (e '' R) = ⋃ j : Option I, A j := by
    rw [iUnion_option]
    change sphereComplement (e '' R) = sphereComplement (e '' inside D) ∪
      ⋃ i : I, ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
    rw [hRI]
    simp only [sphereComplement, image_sdiff e.injective,
      image_sdiff OnePoint.coe_injective, compl_sdiff, image_iUnion, union_comm]
  have hInf (S : Set ℂ) : (∞ : OnePoint ℂ) ∈ sphereComplement S := by
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  change ∀ x ∈ sphereComplement (e '' R), ∃ y ∈ sphereComplement (e '' G),
    y ∈ connectedComponentIn (sphereComplement (e '' R)) x
  intro x hx
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hUnion ▸ hx)
  have hsub : A j ⊆ connectedComponentIn (sphereComplement (e '' R)) x :=
    (hconn j).isPreconnected.subset_connectedComponentIn hxj
      (fun z hz => hUnion.symm ▸ mem_iUnion.mpr ⟨j, hz⟩)
  cases j with
  | none => exact ⟨∞, hInf _, hsub (hInf _)⟩
  | some i =>
    obtain ⟨a, ha, haG⟩ := hw i.val i.property
    have hy : ((e a : ℂ) : OnePoint ℂ) ∈ A (some i) :=
      mem_image_of_mem _ (mem_image_of_mem e ha)
    refine ⟨((e a : ℂ) : OnePoint ℂ), ?_, hsub hy⟩
    rintro ⟨z, hzG, hz⟩
    have hza : z = e a := OnePoint.coe_injective hz
    obtain ⟨b, hb, hbe⟩ := hzG
    exact haG (e.injective (hbe.trans hza) ▸ hb)

end MCWDClassification
