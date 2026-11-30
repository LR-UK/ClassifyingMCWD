module
public import MCWDClassification.PolygonalCrosscutComponentEndpointClosure
public import MCWDClassification.PolygonalConnectorObstacleComponentUniqueness
public import MCWDClassification.PolygonalDistinctBoundaryNonseparation
@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Adding a proper polygonal connector to an UNTOUCHED original boundary
preserves connectedness after all previous CLOSED cuts. The old cut set O
is retained exactly, Ω\O is assumed already connected (the induction
invariant), and O is disjoint from this ORIGINAL boundary. No Jordan
frontier or Jordan closure of the slit domain is assumed or inferred. -/
theorem polygonal_untouched_boundary_crosscut_nonseparating
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) {m : ℕ} (B : PreArc m)
    (hCJ : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier ∈ s)
    (hp : B.vertex 0 ∈ J.carrier)
    (hmeet : J.carrier ∩ B.carrier = {B.vertex 0})
    (hq : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1)) ∈ frontier Ω)
    (O : Set ℂ) (hO : IsClosed O)
    (hOC : Disjoint O (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier))
    (hWc : IsConnected (Ω \ O))
    (hinside : (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier) \
      {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
        EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω \ O) :
    IsConnected ((Ω \ O) \ (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier)) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P := H ⁻¹' B.carrier
  let p := H.symm (B.vertex 0)
  let q := H.symm (B.vertex (m+1))
  let W := Ω \ O
  let F := W \ P
  have hpC : p ∈ H ⁻¹' J.carrier := by
    change H (H.symm (B.vertex 0)) ∈ J.carrier
    simpa only [H.apply_symm_apply] using hp
  have hpF : p ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨_,hCJ,hpC⟩
  have hpnotΩ : p ∉ Ω := (hΩ.frontier_eq ▸ hpF).2
  have hpnot : p ∉ W := fun h => hpnotΩ h.1
  have hqnotΩ : q ∉ Ω := (hΩ.frontier_eq ▸ hq).2
  have hqnot : q ∉ W := fun h => hqnotΩ h.1
  have hW : IsOpen W := hΩ.sdiff hO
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
  have hwΩ : w ∈ W := hinside ⟨hwP,hwEnds⟩
  obtain ⟨e,hwe,he0,hea⟩ := preArc_complex_axis_away_endpoints B hwP hwEnds
  have hn : F.Nonempty := nonempty_open_sdiff_of_interior_axis hW hwΩ e hwe he0 hea
  obtain ⟨x,hx⟩ := hn
  have hpx := polygonal_crosscut_component_approaches_endpoint hW hWc B hpnot hqnot hinside hx
  have hEq : F = connectedComponentIn F x := by
    apply Subset.antisymm
    · intro y hy
      have hpy := polygonal_crosscut_component_approaches_endpoint hW hWc B hpnot hqnot hinside hy
      have hset : F = Ω \ (O ∪ P) := by
        ext z
        change ((z ∈ Ω ∧ z ∉ O) ∧ z ∉ P) ↔ (z ∈ Ω ∧ z ∉ O ∪ P)
        simp only [mem_union,not_or,and_assoc]
      have hpx' : p ∈ closure (connectedComponentIn (Ω \ (O ∪ P)) x) := hset ▸ hpx
      have hpy' : p ∈ closure (connectedComponentIn (Ω \ (O ∪ P)) y) := hset ▸ hpy
      have hxy := polygonal_connector_obstacle_endpoint_components_equal hΩ hΩc s hJ hdis hfront
        J B hCJ hp hmeet O hO hOC x y hpx' hpy'
      have heq : connectedComponentIn F x = connectedComponentIn F y := hset.symm ▸ hxy
      exact heq.symm ▸ mem_connectedComponentIn hy
    · exact connectedComponentIn_subset F x
  have hcF : IsPreconnected F := hEq.symm ▸
    (show IsPreconnected (connectedComponentIn F x) from isPreconnected_connectedComponentIn)
  exact ⟨⟨x,hx⟩,hcF⟩

end MCWDClassification
