module
public import MCWDClassification.JordanHoleSphereComponents
public import MCWDClassification.JordanHoleSphereWitnesses
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification

/-- The actual regularity condition supplies a fixed OUTSIDE-ambient
witness STRICTLY INSIDE every original inner Jordan hole. The strictness
is derived from compact containment of the original target closure. -/
theorem regular_jordan_cell_strict_hole_witnesses
    (e : Plane ≃ₜ ℂ) {D Ω G : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t,TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t,C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t,∀ E ∈ t,C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E))
    (hcell : Ω = inside D \ ⋃ C ∈ t,C ∪ inside C)
    (hfront : frontier Ω = D ∪ ⋃ C ∈ t,C) (hclG : closure Ω ⊆ G)
    (hreg : ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x) :
    ∀ C ∈ t,∃ w ∈ inside C,w ∉ G := by
  intro C hC
  obtain ⟨p,hp⟩ := (hJ C hC).nonempty
  have hpnot : p ∉ Ω := by
    rw [hcell]
    intro hh
    exact hh.2 (mem_iUnion₂.mpr ⟨C,hC,Or.inl hp⟩)
  have hpcomp : ((e p : ℂ) : OnePoint ℂ) ∈ sphereComplement (e '' Ω) := by
    rintro ⟨z,⟨q,hq,rfl⟩,hqp⟩
    exact hpnot (e.injective (OnePoint.coe_injective hqp) ▸ hq)
  obtain ⟨y,hyG,hycomp⟩ := hreg _ hpcomp
  rw [sphere_complement_component_eq_filled_jordan_hole e hD t hJ hCS hfilled hcell
    C hC p (Or.inl hp)] at hycomp
  obtain ⟨z,⟨w,hw,rfl⟩,rfl⟩ := hycomp
  have hwG : w ∉ G := fun h => hyG ⟨e w,mem_image_of_mem e h,rfl⟩
  have hwI : w ∈ inside C := by
    rcases hw with hwC | hwI
    · apply False.elim
      apply hwG
      apply hclG
      apply frontier_subset_closure
      rw [hfront]
      exact Or.inr (mem_iUnion₂.mpr ⟨C,hC,hwC⟩)
    · exact hwI
  exact ⟨w,hwI,hwG⟩

/-- Retained fixed witnesses inside the SAME transported open holes imply
actual spherical regularity of the SAME transported target. Every closed
complementary component and infinity are handled by the checked actual
Jordan-hole theorem, not by a regularity-preservation assumption. -/
theorem transported_jordan_cell_regular_of_fixed_hole_witnesses
    (e : Plane ≃ₜ ℂ) (H : Plane ≃ₜ Plane) {D Ω G : Set Plane}
    (hD : TauCeti.IsJordanCurve D) (t : Finset (Set Plane))
    (hJ : ∀ C ∈ t,TauCeti.IsJordanCurve C)
    (hcell : Ω = inside D \ ⋃ C ∈ t,C ∪ inside C)
    (hw : ∀ C ∈ t,∃ w ∈ H '' inside C,w ∉ G) :
    ∀ x ∈ sphereComplement (e '' (H '' Ω)),∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' (H '' Ω))) x := by
  have hW : ∀ C ∈ t,∃ a ∈ C ∪ inside C,a ∉ H ⁻¹' G := by
    intro C hC
    obtain ⟨w,⟨a,ha,rfl⟩,hwG⟩ := hw C hC
    exact ⟨a,Or.inr ha,hwG⟩
  have hh := sphereComplement_regular_of_jordan_hole_witnesses (H.trans e) hD t hJ hW
  dsimp only at hh
  rw [←hcell] at hh
  have hΩ : (H.trans e) '' Ω = e '' (H '' Ω) := by
    rw [image_image]
    rfl
  have hG : (H.trans e) '' (H ⁻¹' G) = e '' G := by
    change (e ∘ H) '' (H ⁻¹' G) = e '' G
    rw [image_comp,image_preimage_eq _ H.surjective]
  rw [hΩ,hG] at hh
  exact hh

end MCWDClassification
