module
public import MCWDClassification.ClosedArcVertexIntersections
public import Mathlib.Data.Finset.Filter

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification

/-- The two actual local real-chart sectors force exactly two incident
carriers in a closed-arc cover with disjoint interiors. This is a local
topological separation argument; no graph or Jordan conclusion is input. -/
theorem two_incident_carriers_of_two_local_sectors
    {K : Type*} [TopologicalSpace K]
    (F : Finset (Set K)) (V : Set K) (v : K) (hv : v ∈ V)
    (hcover : (⋃ A ∈ F, A) = univ)
    (hgeom : ∀ A ∈ F, IsClosed A ∧ closure (interior A) = A ∧
      Disjoint (interior A) V ∧ frontier A ⊆ V)
    (hdis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint (interior A) (interior B))
    (U L R : Set K) (hU : IsOpen U) (hvU : v ∈ U)
    (hdecomp : U ⊆ L ∪ {v} ∪ R)
    (hcL : IsPreconnected L) (hcR : IsPreconnected R)
    (hnL : L.Nonempty) (hnR : R.Nonempty)
    (hdL : Disjoint L V) (hdR : Disjoint R V)
    (hvL : v ∈ closure L) (hvR : v ∈ closure R) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧
      ∀ C ∈ F, v ∈ frontier C ↔ C = A ∨ C = B := by
  have hsector (S : Set K) (hcS : IsPreconnected S) (hnS : S.Nonempty)
      (hdS : Disjoint S V) (hvS : v ∈ closure S) :
      ∃ A ∈ F, S ⊆ interior A ∧ v ∈ frontier A := by
    obtain ⟨x,hx⟩ := hnS
    have hxU : x ∈ ⋃ A ∈ F, A := by rw [hcover]; trivial
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hxU
    rcases hgeom A hA with ⟨hcl,hdense,havoid,hfront⟩
    have hxi : x ∈ interior A := by
      by_contra hni
      have hxfr : x ∈ frontier A := by rw [frontier,hcl.closure_eq]; exact ⟨hxA,hni⟩
      exact disjoint_left.mp hdS hx (hfront hxfr)
    have hsub := preconnected_subset_interior_of_avoiding_frontier hcS hcl
      (hdS.mono_right hfront) ⟨x,hx,hxi⟩
    have hvA : v ∈ A := by
      rw [←hdense]
      exact closure_mono hsub hvS
    have hvni : v ∉ interior A := fun hvi => disjoint_left.mp havoid hvi hv
    exact ⟨A,hA,hsub,by rw [frontier,hcl.closure_eq]; exact ⟨hvA,hvni⟩⟩
  obtain ⟨A,hA,hLA,hvA⟩ := hsector L hcL hnL hdL hvL
  obtain ⟨B,hB,hRB,hvB⟩ := hsector R hcR hnR hdR hvR
  have hne : A ≠ B := by
    intro heq
    have hsub : U ⊆ A := by
      intro x hx
      rcases hdecomp hx with (hxL | hxv) | hxR
      · exact interior_subset (hLA hxL)
      · have hxv' : x = v := mem_singleton_iff.mp hxv
        rw [hxv']
        exact (hgeom A hA).1.closure_eq ▸ frontier_subset_closure hvA
      · exact heq.symm ▸ interior_subset (hRB hxR)
    have hvi : v ∈ interior A := mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hU.mem_nhds hvU) hsub)
    exact disjoint_left.mp (hgeom A hA).2.2.1 hvi hv
  refine ⟨A,hA,B,hB,hne,?_⟩
  intro C hC
  constructor
  · intro hvC
    have hvCdense : v ∈ closure (interior C) := by
      rw [(hgeom C hC).2.1]
      exact (hgeom C hC).1.closure_eq ▸ frontier_subset_closure hvC
    obtain ⟨x,hxU,hxC⟩ := mem_closure_iff.mp hvCdense U hU hvU
    rcases hdecomp hxU with (hxL | hxv) | hxR
    · left
      by_contra hneC
      exact disjoint_left.mp (hdis C hC A hA hneC) hxC (hLA hxL)
    · have hxv' : x = v := mem_singleton_iff.mp hxv
      subst x
      exact (disjoint_left.mp (hgeom C hC).2.2.1 hxC hv).elim
    · right
      by_contra hneC
      exact disjoint_left.mp (hdis C hC B hB hneC) hxC (hRB hxR)
  · rintro (rfl | rfl)
    · exact hvA
    · exact hvB
end MCWDClassification