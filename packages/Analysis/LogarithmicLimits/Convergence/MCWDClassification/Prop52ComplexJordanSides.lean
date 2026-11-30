module
public import MCWDClassification.Prop52AnnularBoundarySeparation

@[expose] public section
open Set Function Metric Schoenflies
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Exact connection of the complex-plane bounded-side interface with
the existing checked Euclidean-plane Jordan interior. -/
theorem prop52_complex_boundedSide_plane_inside_iff (C : Set ℂ) (x : ℂ) :
    x ∈ prop52BoundedSide C ↔
      EremenkosConjecture.complexPlaneHomeomorph x ∈
        inside (EremenkosConjecture.complexPlaneHomeomorph '' C) := by
  have h := prop52_homeomorph_bounded_side_iff
    EremenkosConjecture.complexPlaneHomeomorph C x
  have hi (K : Set Plane) (p : Plane) : p ∈ TauCeti.filledHull K \ K ↔ p ∈ inside K := by
    simp only [Set.mem_sdiff, TauCeti.mem_filledHull_iff, mem_inside_iff]
    tauto
  exact h.trans (hi _ _)

theorem prop52_jordan_boundedSide_open {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    IsOpen (prop52BoundedSide C) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have he : prop52BoundedSide C = e ⁻¹' inside (e '' C) := by
    ext x; exact prop52_complex_boundedSide_plane_inside_iff C x
  rw [he]
  exact (jordan_curve_isSeparating
    (hC.image e.continuous.continuousOn e.injective.injOn)).isOpen_inside.preimage e.continuous

/-- For an actual complex Jordan curve the filled hull is exactly the
closure of its bounded complementary region. -/
theorem prop52_closure_jordan_boundedSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    closure (prop52BoundedSide C) = TauCeti.filledHull C := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have he : prop52BoundedSide C = e ⁻¹' inside (e '' C) := by
    ext x; exact prop52_complex_boundedSide_plane_inside_iff C x
  rw [he, ← e.preimage_closure, closure_jordan_inside
    (hC.image e.continuous.continuousOn e.injective.injOn)]
  ext x
  have hx : e x ∈ e '' C ↔ x ∈ C := by
    constructor
    · rintro ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy
    · exact mem_image_of_mem e
  change (e x ∈ e '' C ∨ e x ∈ inside (e '' C)) ↔ x ∈ TauCeti.filledHull C
  rw [hx, ← prop52_complex_boundedSide_plane_inside_iff C x]
  change (x ∈ C ∨ (x ∈ TauCeti.filledHull C ∧ x ∉ C)) ↔ x ∈ TauCeti.filledHull C
  constructor
  · rintro (hc | hh)
    · exact TauCeti.subset_filledHull hc
    · exact hh.1
  · intro hh
    by_cases hc : x ∈ C
    · exact Or.inl hc
    · exact Or.inr ⟨hh, hc⟩
end MCWDClassification
