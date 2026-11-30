module
public import MCWDClassification.JordanSeparationBridge
public import Schoenflies.JordanSchoenflies
public import Schoenflies.ArcComplementPrep
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
open Set Schoenflies
namespace MCWDClassification

/-- A plane homeomorphism carries a Jordan interior to the bounded side
of the image curve; boundedness follows from compactness of the closure. -/
theorem mapsTo_jordan_inside_homeomorph (f : Plane ≃ₜ Plane)
    {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    MapsTo f (inside C) (inside (f '' C)) := by
  have hc := jordan_curve_isSeparating hC
  have hb : Bornology.IsBounded (f '' inside C) :=
    (hc.isBounded_inside.isCompact_closure.image f.continuous).isBounded.subset
      (image_mono subset_closure)
  intro x hx
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, heq⟩
    exact hx.1 (f.injective heq ▸ hy)
  · have he := f.image_connectedComponentIn (s := Cᶜ) (x := x) hx.1
    rw [f.image_compl, hc.connectedComponentIn_eq_inside hx] at he
    rw [← he]
    exact hb

/-- Plane homeomorphisms preserve the bounded Jordan regions exactly. -/
theorem homeomorph_image_jordan_inside (f : Plane ≃ₜ Plane)
    {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    f '' inside C = inside (f '' C) := by
  apply Subset.antisymm (mapsTo_jordan_inside_homeomorph f hC).image_subset
  intro y hy
  have hy' := mapsTo_jordan_inside_homeomorph f.symm
    (hC.image f.continuous.continuousOn f.injective.injOn) hy
  have he : f.symm '' (f '' C) = C := by
    simp only [image_image, f.symm_apply_apply, image_id']
  rw [he] at hy'
  exact ⟨f.symm y, hy', f.apply_symm_apply y⟩

/-- The proved relative Schoenflies theorem supplies a global chart taking
a Jordan curve to the model square boundary and its inside to the open square. -/
theorem exists_jordan_plane_normalization {C : Set Plane}
    (hC : TauCeti.IsJordanCurve C) :
    ∃ f : Plane ≃ₜ Plane, f '' C = modelCurve ∧
      f '' inside C = Plane.openSquare 0 1 := by
  have hc := schoenflies_jordan_of_tauCeti hC
  obtain ⟨e⟩ := hc.homeomorph_modelCurve
  obtain ⟨f, hf⟩ := jordan_schoenflies_of_homeomorph hc isJordanCurve_modelCurve e
  have himage : f '' C = modelCurve := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hf ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      rw [hf x]
      exact congrArg Subtype.val hx
  refine ⟨f, himage, ?_⟩
  rw [homeomorph_image_jordan_inside f hC, himage, modelCurve_eq_frontier,
    inside_frontier_closedSquare]

end MCWDClassification
