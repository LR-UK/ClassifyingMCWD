module
public import MCWDClassification.SurfaceBoundaryJordanRecognition

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- A point of one member of a finite disjoint closed family has an
ambient open neighbourhood meeting no other member. -/
theorem exists_open_meeting_single_closed_piece
    {X : Type*} [TopologicalSpace X] (J : Finset (Set X))
    (hclosed : ∀ C ∈ J, IsClosed C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (C : Set X) (hC : C ∈ J) (p : X) (hp : p ∈ C) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, x ∈ (⋃ D ∈ J, D) → x ∈ C := by
  classical
  let V : Set X := (⋃ D ∈ J.erase C, D)ᶜ
  have hV : IsOpen V :=
    (isClosed_biUnion_finset
      (fun D hD => hclosed D (Finset.mem_of_mem_erase hD))).isOpen_compl
  have hpV : p ∈ V := by
    intro hpall
    obtain ⟨D,hDj,hpD⟩ : ∃ D, D ∈ J.erase C ∧ p ∈ D := by
      simpa only [mem_iUnion,exists_prop] using hpall
    exact Set.disjoint_left.mp
      (hdis D (Finset.mem_of_mem_erase hDj) C hC (Finset.mem_erase.mp hDj).1) hpD hp
  refine ⟨V,hV,hpV,?_⟩
  intro x hx hxJ
  obtain ⟨D,hD,hxD⟩ : ∃ D, D ∈ J ∧ x ∈ D := by
    simpa only [mem_iUnion,exists_prop] using hxJ
  by_cases hDC : D = C
  · exact hDC ▸ hxD
  · exact (hx (mem_iUnion.mpr ⟨D,mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hDC,hD⟩,hxD⟩⟩)).elim

/-- An actual boundary coordinate may be restricted so that its whole
local frontier belongs to the specified actual boundary circle. -/
theorem exists_halfplane_coordinate_meeting_single_boundary_circle
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = frontier S)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (C : Set X) (hC : C ∈ J) (p : X) (hp : p ∈ C) :
    ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
      (∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) ∧
      (∀ x ∈ e.source, x ∈ frontier S ↔ x ∈ C) := by
  have hCf : C ⊆ frontier S := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hC,hx⟩⟩
  obtain ⟨V,hV,hpV,hone⟩ := exists_open_meeting_single_closed_piece
    J (fun D hD => (hJordan D hD).isClosed) hdis C hC p hp
  obtain ⟨e,hpe,he⟩ := hboundary p (hCf hp)
  let q := e.restrOpen V hV
  refine ⟨q,⟨hpe,hpV⟩,?_,?_⟩
  · intro x hx
    exact he x hx.1
  · intro x hx
    constructor
    · intro hxf
      apply hone x hx.2
      rwa [hcover]
    · exact fun hxC => hCf hxC

end MCWDClassification
#print axioms MCWDClassification.exists_open_meeting_single_closed_piece
#print axioms MCWDClassification.exists_halfplane_coordinate_meeting_single_boundary_circle
