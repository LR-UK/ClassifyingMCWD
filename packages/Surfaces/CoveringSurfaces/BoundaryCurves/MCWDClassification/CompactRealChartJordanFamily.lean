module
public import MCWDClassification.CompactRealChartNamedDrawing
public import MCWDClassification.NamedCurvedDrawingJordanComponents
@[expose] public section
noncomputable section
open Set Schoenflies
namespace MCWDClassification
/-- A compact plane set with actual real-line charts is exactly a finite
pairwise disjoint union of Jordan curves. The finite subdivision, named-edge
multigraph and curved cycle decomposition are all constructed in the proof. -/
theorem exists_disjoint_jordan_family_of_compact_real_charts
    (K : Set Plane) (hK : IsCompact K)
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source) :
    ∃ J : Finset (Set Plane), (⋃ C ∈ J, C) = K ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  obtain ⟨G,d,hfin,hdraw,hcarrier,_,hdeg⟩ :=
    exists_named_degree_two_drawing_of_compact_real_charts K hK hcharts ∅
  have := hfin
  obtain ⟨J,hunion,hJordan,hdis⟩ := hdraw.exists_disjoint_jordan_family_of_degree_two hdeg
  exact ⟨J,hunion.trans hcarrier,hJordan,hdis⟩
end MCWDClassification
