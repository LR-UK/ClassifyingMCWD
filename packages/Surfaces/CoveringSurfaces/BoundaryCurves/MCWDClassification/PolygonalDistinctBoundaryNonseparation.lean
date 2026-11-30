module
public import MCWDClassification.PolygonalCrosscutComponentEndpointClosure
public import MCWDClassification.PolygonalConnectorEndpointComponentUniqueness
@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- An actual curve chart inside an open set derives a point off the
curve by one of its genuine approaching open plaques. -/
theorem nonempty_open_sdiff_of_interior_axis
    {Ω P : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hwΩ : w ∈ Ω)
    (e : OpenPartialHomeomorph ℂ ℂ) (hwe : w ∈ e.source) (he0 : e w = 0)
    (hea : ∀ z ∈ e.source,z ∈ P ↔ (e z).re = 0) : (Ω \ P).Nonempty := by
  have hwP : w ∈ P := (hea w hwe).mpr (by rw [he0];rfl)
  obtain ⟨A,hAΩ⟩ := exists_twoSidedCurvePlaque_axis_within_open e hwe he0 hea hΩ hwΩ
  have hwcl : w ∈ closure A.lower := (A.approaches ⟨hwP,A.mem_neighborhood⟩).1
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hwcl univ isOpen_univ (mem_univ _)
  have hyt : y ∈ A.lower ∪ A.upper := Or.inl hy
  rw [A.union_eq] at hyt
  exact ⟨y,hAΩ hyt.1,hyt.2⟩

/-- GENUINE distinct-boundary connector NONSEPARATION: the complement in
Ω of the SAME original proper polygonal crosscut is nonempty and CONNECTED.
The first endpoint meets its selected Jordan boundary member ONLY there;
therefore the other endpoint lies on a different member. Endpoint approach,
all literal3branch bank contacts and component identification are DERIVED.
This does not assert a slit closure is Jordan or a global q-cut system. -/
theorem polygonal_distinct_boundary_crosscut_nonseparating
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0})
    (hq : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1)) ∈ frontier Ω)
    (hinside : (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier) \
      {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
        EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω) :
    IsConnected (Ω \ (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier)) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P := H ⁻¹' B.carrier
  let p := H.symm (B.vertex 0)
  let q := H.symm (B.vertex (m+1))
  let F := Ω \ P
  have hpC : p ∈ H ⁻¹' J.carrier := by
    change H (H.symm (B.vertex 0)) ∈ J.carrier
    simpa only [H.apply_symm_apply] using hp
  have hpF : p ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨_,hCJ,hpC⟩
  have hpnot : p ∉ Ω := (hΩ.frontier_eq ▸ hpF).2
  have hqnot : q ∉ Ω := (hΩ.frontier_eq ▸ hq).2
  obtain ⟨δ,hδc,hδi,hδimage,hδ0,hδ1⟩ := preArc_complex_unit_embedding B
  have hδP : δ '' Icc 0 1 = P := hδimage
  let w := δ (1/2)
  have hhalf : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hwP : w ∈ P := hδP ▸ ⟨1/2,hhalf,rfl⟩
  have hne0 : w ≠ p := by
    intro he
    have hh := hδi hhalf (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (he.trans hδ0.symm)
    norm_num at hh
  have hne1 : w ≠ q := by
    intro he
    have hh := hδi hhalf (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (he.trans hδ1.symm)
    norm_num at hh
  have hwEnds : w ∉ ({p,q} : Set ℂ) := by
    simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hne0 hne1
  have hwΩ : w ∈ Ω := hinside ⟨hwP,hwEnds⟩
  obtain ⟨e,hwe,he0,hea⟩ := preArc_complex_axis_away_endpoints B hwP hwEnds
  have hn : F.Nonempty := nonempty_open_sdiff_of_interior_axis hΩ hwΩ e hwe he0 hea
  obtain ⟨x,hx⟩ := hn
  have hpx := polygonal_crosscut_component_approaches_endpoint hΩ hΩc B hpnot hqnot hinside hx
  have hEq : F = connectedComponentIn F x := by
    apply Subset.antisymm
    · intro y hy
      have hpy := polygonal_crosscut_component_approaches_endpoint hΩ hΩc B hpnot hqnot hinside hy
      have hxy := polygonal_connector_endpoint_components_equal hΩ hΩc s hJ hdis hfront J B hCJ hp hmeet x y hpx hpy
      exact hxy.symm ▸ mem_connectedComponentIn hy
    · exact connectedComponentIn_subset F x
  have hcF : IsPreconnected F := hEq.symm ▸
    (show IsPreconnected (connectedComponentIn F x) from isPreconnected_connectedComponentIn)
  exact ⟨⟨x,hx⟩,hcF⟩

end MCWDClassification
