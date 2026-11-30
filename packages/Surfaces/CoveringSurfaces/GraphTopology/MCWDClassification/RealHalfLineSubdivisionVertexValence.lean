module
public import MCWDClassification.ExplicitOpenEdgeLocalValence
public import MCWDClassification.RealChartArcEndpoints
public import MCWDClassification.RealChartFiniteVertexSectors
public import MCWDClassification.HalfLineFiniteVertexSector

@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- A real-chart vertex in an actual explicit embedded-interval subdivision
has exactly two incident carriers. Endpoint non-interiority is DERIVED
from the real chart and the original injective parametrization. -/
theorem explicit_arc_subdivision_real_vertex_two_incident
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (F : Finset (Set K)) (V : Set K) (hV : V.Finite) (v : K) (hv : v ∈ V)
    (hcover : (⋃ A ∈ F,A) = univ)
    (hgeom : ∀ A ∈ F,IsOpen (A \ V) ∧ closure (A \ V) = A ∧ frontier (A \ V) ⊆ V)
    (hdis : ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V))
    (hparam : ∀ A ∈ F,∃ (γ : ℝ → K) (a b : ℝ),a < b ∧
      ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧
      A = γ '' Icc a b ∧ A \ V = γ '' Ioo a b)
    (e : OpenPartialHomeomorph K ℝ) (he : v ∈ e.source) :
    ∃ A ∈ F,∃ B ∈ F,A ≠ B ∧ ∀ C ∈ F,v ∈ C ↔ C = A ∨ C = B := by
  have hnoint (A : Set K) (hA : A ∈ F) (hvA : v ∈ A) : v ∉ interior A := by
    obtain ⟨γ,a,b,hab,hc,hi,hclosed,hopen⟩ := hparam A hA
    obtain ⟨t,ht,hγt⟩ := hclosed ▸ hvA
    have htend : t = a ∨ t = b := by
      by_cases ha : t = a
      · exact Or.inl ha
      by_cases hb : t = b
      · exact Or.inr hb
      have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩
      have hγO : γ t ∈ A \ V := hopen ▸ mem_image_of_mem γ ht'
      exact (hγO.2 (hγt.symm ▸ hv)).elim
    rw [hclosed,←hγt]
    exact embedded_interval_endpoint_not_interior_of_real_chart γ a b hab hc hi t htend e
      (by rw [hγt];exact he)
  obtain ⟨U,L,R,hU,hvU,hdecomp,hcL,hcR,hnL,hnR,hdL,hdR,hvL,hvR⟩ :=
    exists_two_real_chart_sectors_avoiding_finite_vertices V hV v e he
  exact two_incident_carriers_of_two_explicit_local_sectors F V v hv hcover hgeom hdis hnoint
    U L R hU hvU hdecomp hcL hcR hnL hnR hdL hdR hvL hvR

/-- A true endpoint with a centred half-line chart has exactly ONE incident
carrier in the actual explicit subdivision. No degree or incidence bound
is assumed, and ambient interior of a closed carrier is not substituted
for its designated open edge. -/
theorem explicit_arc_subdivision_halfline_vertex_one_incident
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (F : Finset (Set K)) (V : Set K) (hV : V.Finite) (v : K) (hv : v ∈ V)
    (hcover : (⋃ A ∈ F,A) = univ)
    (hgeom : ∀ A ∈ F,IsOpen (A \ V) ∧ closure (A \ V) = A ∧ frontier (A \ V) ⊆ V)
    (hdis : ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V))
    (e : OpenPartialHomeomorph K NNReal) (he : v ∈ e.source) (he0 : e v = 0) :
    ∃ A ∈ F,∀ C ∈ F,v ∈ C ↔ C = A := by
  obtain ⟨U,S,hU,hvU,hdecomp,hcS,hnS,hdS,hvS⟩ :=
    exists_one_halfline_chart_sector_avoiding_finite_vertices V hV v e he he0
  exact one_incident_carrier_of_one_local_sector F V v hv hcover hgeom hdis
    U S hU hvU hdecomp hcS hnS hdS hvS

end MCWDClassification
