module
public import MCWDClassification.JordanFrontierHalfSpace
public import MCWDClassification.ClosedHalfSpaceCharts
public import MCWDClassification.SurfaceTriangulation
public import MCWDClassification.ProperHolomorphicSelectedBoundaries
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The actual closure of a connected open plane domain with finite
disjoint Jordan frontier admits a half-space atlas. Preferred charts
recognise the actual plane frontier by coordinate zero. No boundary atlas
is supplied as a hypothesis. -/
theorem exists_jordan_closure_chartedSpace
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ c : ChartedSpace (EuclideanHalfSpace 2) ↥(closure U),
      let := c
      ∀ p : ↥(closure U), (p : ℂ) ∈ frontier U ↔
        (chartAt (EuclideanHalfSpace 2) p p).val 0 = 0 := by
  classical
  have hcharts : ∀ p : ↥(closure U),
      ∃ e : OpenPartialHomeomorph ↥(closure U) (EuclideanHalfSpace 2),
        p ∈ e.source ∧ ((p : ℂ) ∈ frontier U ↔ (e p).val 0 = 0) := by
    intro p
    obtain ⟨V, hV, hpV, G, hbd, hG⟩ :=
      exists_jordan_closure_halfspace_coordinate hU hUc s hJ hdis hfront p.property
    obtain ⟨e, hpe, heG⟩ := exists_halfspace_chart_of_ambient_coordinate hV G hG hpV
    refine ⟨e, hpe, ?_⟩
    rw [heG]
    exact hbd
  choose e he hb using hcharts
  let c : ChartedSpace (EuclideanHalfSpace 2) ↥(closure U) := {
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun p => mem_range_self p }
  exact ⟨c, hb⟩

/-- Apply the checked Moise–Radó theorem to the actual compact Jordan-
bordered domain closure. The half-space atlas is constructed above; no
manifold or triangulation hypothesis is assumed for the domain. -/
theorem exists_finite_geometric_complex_of_jordan_closure
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hK : IsCompact (closure U))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      K.faces.Finite ∧ (∀ t ∈ K.faces, t.card ≤ 3) ∧
      Nonempty (K.space ≃ₜ ↥(closure U)) := by
  obtain ⟨c, hc⟩ := exists_jordan_closure_chartedSpace hU hUc s hJ hdis hfront
  let := c
  let : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp hK
  let : ConnectedSpace ↥(closure U) := isConnected_iff_connectedSpace.mp hUc.closure
  exact exists_finite_geometric_complex_of_compact_surface ↥(closure U)

/-- The actual selected compact preimage-domain closures in Bolsch's
proper-map argument admit finite geometric triangulations. All boundary
and atlas inputs come from the original proper holomorphic map. -/
theorem proper_holomorphic_selected_component_finite_triangulation
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ s, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0)
    {a : ℂ} (ha : a ∈ (U : Set ℂ) ∩ f ⁻¹' Ω) :
    let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
    ∃ (W : Type) (_ : Fintype W) (K : Geometry.SimplicialComplex ℝ (W → ℝ)),
      K.faces.Finite ∧ (∀ t ∈ K.faces, t.card ≤ 3) ∧
      Nonempty (K.space ≃ₜ ↥(closure A)) := by
  obtain ⟨hAo, hAc, hAcl, hclU, hAn, hmap, hmapF, hregs,
      t, r, hPt, hrt, hTJ, hTD, hTU, hAr, hcomp⟩ :=
    proper_holomorphic_selected_component_jordan_boundary U V hm hf hp ho
      Ω hΩ hΩc hΩV s hJ hdis hΩfront hreg ha
  exact exists_finite_geometric_complex_of_jordan_closure hAo hAc hAcl r
    (fun C hCr => hTJ C (hrt hCr))
    (fun C hCr D hDr hCD => hTD C (hrt hCr) D (hrt hDr) hCD) hAr

/-- For the actual closure atlas constructed above, the manifold boundary
is exactly the plane frontier and the manifold interior is the original
open domain. This uses the preferred-chart definition at C0. -/
theorem exists_jordan_closure_chartedSpace_boundary
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    ∃ c : ChartedSpace (EuclideanHalfSpace 2) ↥(closure U),
      let := c
      (modelWithCornersEuclideanHalfSpace 2).boundary ↥(closure U) =
          (Subtype.val : ↥(closure U) → ℂ) ⁻¹' frontier U ∧
        (modelWithCornersEuclideanHalfSpace 2).interior ↥(closure U) =
          (Subtype.val : ↥(closure U) → ℂ) ⁻¹' U := by
  obtain ⟨c, hc⟩ := exists_jordan_closure_chartedSpace hU hUc s hJ hdis hfront
  let := c
  have hb (p : ↥(closure U)) :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint p ↔
        (p : ℂ) ∈ frontier U := by
    rw [ModelWithCorners.IsBoundaryPoint, frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (chartAt (EuclideanHalfSpace 2) p p).val 0 ↔ (p : ℂ) ∈ frontier U
    exact eq_comm.trans (hc p).symm
  refine ⟨c, ?_, ?_⟩
  · ext p
    exact hb p
  · ext p
    change (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p ↔ (p : ℂ) ∈ U
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb p]
    simp only [frontier, mem_sdiff, hU.interior_eq, p.property, true_and, not_not]

end MCWDClassification
