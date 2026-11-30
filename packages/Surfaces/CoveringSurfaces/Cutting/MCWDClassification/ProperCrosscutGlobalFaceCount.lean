module
public import MCWDClassification.ProperCrosscutAllFaces
public import MCWDClassification.JordanClosureExteriorComponents

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Graph
namespace Graph

/-- The actual global face count splits into the source-piece count plus
ONE unchanged exterior component per original Jordan boundary. This is an
exact physical face identity/count, not a planar Euler formula. It permits
arbitrary curved proper cuts and graph bridges/parallel edges. -/
theorem all_faces_encard_eq_source_piece_encard_add_boundary_card
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C) (hCc : IsConnected C)
    (hCk : IsCompact (closure C)) (s : Finset (Set Plane))
    (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier C = ⋃ B ∈ s,B)
    (hpoint : pointSet G d = frontier C ∪ K) (hKC : K ⊆ closure C) :
    (face G d '' exterior G d).encard =
      (connectedComponentIn (C \ K) '' (C \ K)).encard + (s.card : ℕ∞) := by
  rw [all_faces_eq_source_pieces_union_original_exterior hC hpoint hKC,
    encard_union_eq source_pieces_disjoint_original_exterior,
    MCWDClassification.jordan_closure_exterior_component_encard hC hCc hCk s hJ hdis hfront]

/-- Global faces are genuinely finite once the actual source-piece
finiteness is proved. No finite-face-set premise is introduced. -/
theorem finite_all_faces_of_finite_source_pieces_jordan_boundary
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C) (hCc : IsConnected C)
    (hCk : IsCompact (closure C)) (s : Finset (Set Plane))
    (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier C = ⋃ B ∈ s,B)
    (hpoint : pointSet G d = frontier C ∪ K) (hKC : K ⊆ closure C)
    (hpieces : (connectedComponentIn (C \ K) '' (C \ K)).Finite) :
    (face G d '' exterior G d).Finite := by
  apply encard_lt_top_iff.mp
  rw [all_faces_encard_eq_source_piece_encard_add_boundary_card hC hCc hCk s hJ hdis hfront hpoint hKC]
  exact ENat.add_lt_top.mpr ⟨hpieces.encard_lt_top,ENat.natCast_lt_top _⟩

/-- The signed NATURAL finite count retains the same original pieces and
all original holes, suitable for the later Euler step. No subtraction of
an infinite count or arbitrary curved Euler identity is used. -/
theorem all_faces_ncard_eq_source_piece_ncard_add_boundary_card
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}
    {C K : Set Plane} (hC : IsOpen C) (hCc : IsConnected C)
    (hCk : IsCompact (closure C)) (s : Finset (Set Plane))
    (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier C = ⋃ B ∈ s,B)
    (hpoint : pointSet G d = frontier C ∪ K) (hKC : K ⊆ closure C)
    (hpieces : (connectedComponentIn (C \ K) '' (C \ K)).Finite) :
    (face G d '' exterior G d).ncard =
      (connectedComponentIn (C \ K) '' (C \ K)).ncard + s.card := by
  have hcount := all_faces_encard_eq_source_piece_encard_add_boundary_card
    hC hCc hCk s hJ hdis hfront hpoint hKC
  rw [hpieces.encard_eq_coe,← ncard_def] at hcount
  have hfaces := finite_all_faces_of_finite_source_pieces_jordan_boundary
    hC hCc hCk s hJ hdis hfront hpoint hKC hpieces
  rw [hfaces.encard_eq_coe,← ncard_def,← ENat.natCast_add] at hcount
  exact_mod_cast hcount

end Graph

