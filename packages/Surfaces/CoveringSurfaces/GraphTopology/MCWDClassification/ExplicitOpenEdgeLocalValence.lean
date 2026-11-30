module
public import MCWDClassification.ExplicitOpenEdgeIntersections
@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- A genuine connected local sector avoiding the vertices is contained
in one actual open edge, and its limiting vertex belongs to that carrier. -/
theorem local_sector_in_explicit_open_edge
    {K : Type*} [TopologicalSpace K]
    (F : Finset (Set K)) (V : Set K) (v : K)
    (hcover : (⋃ A ∈ F,A) = univ)
    (hgeom : ∀ A ∈ F,IsOpen (A \ V) ∧ closure (A \ V) = A ∧ frontier (A \ V) ⊆ V)
    (S : Set K) (hcS : IsPreconnected S) (hnS : S.Nonempty)
    (hdS : Disjoint S V) (hvS : v ∈ closure S) :
    ∃ A ∈ F,S ⊆ A \ V ∧ v ∈ A := by
  obtain ⟨x,hx⟩ := hnS
  have hxU : x ∈ ⋃ A ∈ F,A := by rw [hcover];trivial
  obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hxU
  have hxO : x ∈ A \ V := ⟨hxA,fun hv => disjoint_left.mp hdS hx hv⟩
  have hsub := preconnected_subset_open_edge_of_avoiding_frontier hcS (hgeom A hA).1
    (hdS.mono_right (hgeom A hA).2.2) ⟨x,hx,hxO⟩
  exact ⟨A,hA,hsub,(hgeom A hA).2.1 ▸ closure_mono hsub hvS⟩

/-- A one-sided local chart sector forces exactly one incident carrier.
Regular open edges are A minus V; no ambient-interior identity is used. -/
theorem one_incident_carrier_of_one_local_sector
    {K : Type*} [TopologicalSpace K]
    (F : Finset (Set K)) (V : Set K) (v : K) (hv : v ∈ V)
    (hcover : (⋃ A ∈ F,A) = univ)
    (hgeom : ∀ A ∈ F,IsOpen (A \ V) ∧ closure (A \ V) = A ∧ frontier (A \ V) ⊆ V)
    (hdis : ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V))
    (U S : Set K) (hU : IsOpen U) (hvU : v ∈ U)
    (hdecomp : U ⊆ S ∪ {v}) (hcS : IsPreconnected S)
    (hnS : S.Nonempty) (hdS : Disjoint S V) (hvS : v ∈ closure S) :
    ∃ A ∈ F,∀ C ∈ F,v ∈ C ↔ C = A := by
  classical
  obtain ⟨A,hA,hSA,hvA⟩ := local_sector_in_explicit_open_edge F V v hcover hgeom S hcS hnS hdS hvS
  refine ⟨A,hA,?_⟩
  intro C hC
  constructor
  · intro hvC
    have hvCdense : v ∈ closure (C \ V) := (hgeom C hC).2.1.symm ▸ hvC
    obtain ⟨x,hxU,hxC⟩ := mem_closure_iff.mp hvCdense U hU hvU
    have hxS : x ∈ S := by
      rcases hdecomp hxU with hxS | hxv
      · exact hxS
      · have he : x = v := mem_singleton_iff.mp hxv
        exact (hxC.2 (he.symm ▸ hv)).elim
    by_contra hne
    exact disjoint_left.mp (hdis C hC A hA hne) hxC (hSA hxS)
  · rintro rfl
    exact hvA

/-- Two actual local sectors force exactly two incident carriers if this
vertex is not interior to any incident closed carrier. The latter is proved
from real charts and the actual embedded interval endpoints in the adapter. -/
theorem two_incident_carriers_of_two_explicit_local_sectors
    {K : Type*} [TopologicalSpace K]
    (F : Finset (Set K)) (V : Set K) (v : K) (hv : v ∈ V)
    (hcover : (⋃ A ∈ F,A) = univ)
    (hgeom : ∀ A ∈ F,IsOpen (A \ V) ∧ closure (A \ V) = A ∧ frontier (A \ V) ⊆ V)
    (hdis : ∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ V) (B \ V))
    (hnoint : ∀ A ∈ F,v ∈ A → v ∉ interior A)
    (U L R : Set K) (hU : IsOpen U) (hvU : v ∈ U)
    (hdecomp : U ⊆ L ∪ {v} ∪ R)
    (hcL : IsPreconnected L) (hcR : IsPreconnected R)
    (hnL : L.Nonempty) (hnR : R.Nonempty)
    (hdL : Disjoint L V) (hdR : Disjoint R V)
    (hvL : v ∈ closure L) (hvR : v ∈ closure R) :
    ∃ A ∈ F,∃ B ∈ F,A ≠ B ∧ ∀ C ∈ F,v ∈ C ↔ C = A ∨ C = B := by
  classical
  obtain ⟨A,hA,hLA,hvA⟩ := local_sector_in_explicit_open_edge F V v hcover hgeom L hcL hnL hdL hvL
  obtain ⟨B,hB,hRB,hvB⟩ := local_sector_in_explicit_open_edge F V v hcover hgeom R hcR hnR hdR hvR
  have hne : A ≠ B := by
    intro heq
    have hsub : U ⊆ A := by
      intro x hx
      rcases hdecomp hx with (hxL | hxv) | hxR
      · exact (hLA hxL).1
      · exact (mem_singleton_iff.mp hxv).symm ▸ hvA
      · exact heq.symm ▸ (hRB hxR).1
    exact hnoint A hA hvA (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hU.mem_nhds hvU) hsub))
  refine ⟨A,hA,B,hB,hne,?_⟩
  intro C hC
  constructor
  · intro hvC
    have hvCdense : v ∈ closure (C \ V) := (hgeom C hC).2.1.symm ▸ hvC
    obtain ⟨x,hxU,hxC⟩ := mem_closure_iff.mp hvCdense U hU hvU
    rcases hdecomp hxU with (hxL | hxv) | hxR
    · left
      by_contra hneC
      exact disjoint_left.mp (hdis C hC A hA hneC) hxC (hLA hxL)
    · have he : x = v := mem_singleton_iff.mp hxv
      exact (hxC.2 (he.symm ▸ hv)).elim
    · right
      by_contra hneC
      exact disjoint_left.mp (hdis C hC B hB hneC) hxC (hRB hxR)
  · rintro (rfl | rfl)
    · exact hvA
    · exact hvB

end MCWDClassification
