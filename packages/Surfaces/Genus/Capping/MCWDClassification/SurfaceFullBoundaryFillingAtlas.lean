module
public import MCWDClassification.SurfaceFiniteFillingPointCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification

/-- Filling the whole actual boundary family leaves every point with a
planar chart. This is an atlas on the actual finite gluing, rather than
on an abstract comparison surface. -/
theorem exists_chartedSpace_on_full_boundary_filling
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = frontier S)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {Y : TopCat} {i : TopCat.of (closure S) ⟶ Y} {L : List (Set (closure S))}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) Y i L)
    (hL : ∀ D ∈ L, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E)
    (hN : L.Nodup)
    (hAll : ∀ x : closure S, x.val ∈ frontier S → ∃ D ∈ L, x ∈ D) :
    Nonempty (ChartedSpace ℂ Y) := by
  classical
  have hcharts := point_charts_on_partial_boundary_filling
    S hS J hcover hJordan hdis hboundary steps hL hN
  have hall : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℂ, y ∈ e.source := by
    intro y
    by_cases hy : y ∈ range i
    · obtain ⟨x,rfl⟩ := hy
      by_cases hx : x.val ∈ S
      · exact hcharts.1 x (Or.inl hx)
      · have hxf : x.val ∈ frontier S :=
          ⟨x.property,by simpa only [hS.interior_eq] using hx⟩
        exact hcharts.1 x (Or.inr (hAll x hxf))
    · exact hcharts.2 y hy
  choose e he using hall
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun p => mem_range_self p }⟩

end MCWDClassification
#print axioms MCWDClassification.exists_chartedSpace_on_full_boundary_filling
