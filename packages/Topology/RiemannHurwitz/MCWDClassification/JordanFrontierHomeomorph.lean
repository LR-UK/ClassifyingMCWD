module
public import MCWDClassification.CountableJordanBoundarySelection

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Transport the SAME finite disjoint Jordan frontier along an ambient
homeomorphism, preserving every curve and the exact frontier union. -/
theorem exists_finite_jordan_frontier_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) (s : Finset (Set X))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier S = ⋃ C ∈ s, C) :
    ∃ t : Finset (Set Y), t = s.image (fun C => e '' C) ∧
      (∀ C ∈ t, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D) ∧
      frontier (e '' S) = ⋃ C ∈ t, C := by
  classical
  let t := s.image (fun C => e '' C)
  have hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C := by
    intro C hCt
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    exact (hJ D hDs).image_homeomorph e
  have hdt : ∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D := by
    intro C hCt D hDt hne
    obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hCt
    obtain ⟨B, hBs, rfl⟩ := Finset.mem_image.mp hDt
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := e.injective hyx
    subst y
    exact disjoint_left.mp
      (hdis A hAs B hBs (fun heq => hne (congrArg (fun C => e '' C) heq))) hx hy
  refine ⟨t, rfl, hJt, hdt, ?_⟩
  rw [← e.image_frontier, hfront]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨C, hCs, hxC⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨e '' C, Finset.mem_image.mpr ⟨C, hCs, rfl⟩,
      mem_image_of_mem e hxC⟩
  · intro hz
    obtain ⟨C, hCt, hzC⟩ := mem_iUnion₂.mp hz
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    obtain ⟨x, hx, rfl⟩ := hzC
    exact mem_image_of_mem e (mem_iUnion₂.mpr ⟨D, hDs, hx⟩)

end MCWDClassification
