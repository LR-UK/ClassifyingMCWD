module
public import MCWDClassification.BoundedComplementaryJordanCell
public import MCWDClassification.JordanHoleSphereComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- The bounded complementary image in Bolsch's regularity argument
cannot have compact closure inside the ambient target: regularity supplies
an outside-target point in its WHOLE closed complementary component. -/
theorem regular_jordan_domain_bounded_complementary_cell_not_contained
    (e : Plane ≃ₜ ℂ) {D Ω O G : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t, C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t, ∀ E ∈ t, C ≠ E →
      Disjoint (C ∪ inside C) (E ∪ inside E))
    (hΩ : Ω = inside D \ ⋃ C ∈ t, C ∪ inside C)
    (hF : frontier Ω = D ∪ ⋃ C ∈ t, C)
    (hOo : IsOpen O) (hOc : IsConnected O) (hOk : IsCompact (closure O))
    (hdis : Disjoint O Ω) (hOF : frontier O ⊆ frontier Ω)
    (hreg : ∀ x ∈ sphereComplement (e '' Ω), ∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x) :
    ¬ closure O ⊆ G := by
  obtain ⟨C, hCt, hOC⟩ := bounded_open_complementary_jordan_cell
    hD t hJ hCS hfilled hΩ hF hOo hOc hOk hdis hOF
  obtain ⟨p, hp⟩ := hOc.nonempty
  have hpI : p ∈ inside C := hOC ▸ hp
  have hpfilled : p ∈ C ∪ inside C := Or.inr hpI
  have hpnot : p ∉ Ω := disjoint_left.mp hdis hp
  have hpcomp : ((e p : ℂ) : OnePoint ℂ) ∈ sphereComplement (e '' Ω) := by
    rintro ⟨z, ⟨q, hq, rfl⟩, hz⟩
    exact hpnot (e.injective (OnePoint.coe_injective hz) ▸ hq)
  obtain ⟨y, hyG, hycomp⟩ := hreg _ hpcomp
  rw [sphere_complement_component_eq_filled_jordan_hole e hD t hJ hCS hfilled hΩ
    C hCt p hpfilled] at hycomp
  intro hclG
  obtain ⟨z, ⟨q, hq, rfl⟩, rfl⟩ := hycomp
  apply hyG
  refine ⟨e q, ?_, rfl⟩
  refine mem_image_of_mem e (hclG ?_)
  rw [hOC, closure_jordan_inside (hJ C hCt)]
  exact hq

end MCWDClassification
