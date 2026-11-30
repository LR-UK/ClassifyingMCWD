module
public import MCWDClassification.ProperHolomorphicSelectedBoundaries
public import MCWDClassification.ProperHolomorphicBoundaryComponentCount
public import MCWDClassification.FiniteClosedFamilyComponentCardinality
public import MCWDClassification.ConnectedComponentsClopenCounts

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The geometric boundary-count inequality in Bolsch (3.15) for the
actual selected preimage component. The common positive degree is obtained
from the proper holomorphic map, not assumed; both source and target
boundary families and all fibre transports refer to the original domains.
This is the boundary-count step, not the RH identity (3.16). -/
theorem proper_holomorphic_selected_boundary_component_bound
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) [PreconnectedSpace V]
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ s, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0)
    {a : ℂ} (ha : a ∈ (U : Set ℂ) ∩ f ⁻¹' Ω) :
    let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
    ∃ d : ℕ, 0 < d ∧ (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      ENat.card (ConnectedComponents ↥(frontier A)) ≤ ((d * s.card : ℕ) : ℕ∞) := by
  let A := connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a
  let : Nonempty U := ⟨⟨a, ha.1⟩⟩
  obtain ⟨d, hdpos, hd⟩ := exists_finite_analytic_degree_of_proper_open U V hm hf hp ho
  obtain ⟨_, _, _, _, _, _, _, _, t, r, hP, hrt, hTJ, hTD, _, hAr, _⟩ :=
    proper_holomorphic_selected_component_jordan_boundary U V hm hf hp ho
      Ω hΩ hΩc hΩV s hJ hdis hΩfront hreg ha
  have hCV : ∀ C ∈ s, C ⊆ V := by
    intro C hCs z hzC
    apply hΩV
    apply frontier_subset_closure
    rw [hΩfront]
    exact mem_iUnion₂.mpr ⟨C, hCs, hzC⟩
  have hfull := proper_holomorphic_boundary_components_le_degree U V hm hf hp ho s hJ hCV
    (fun z hz hzf => hreg z hz (hΩfront.symm ▸ hzf)) d hd
  rw [← hΩfront] at hfull
  have htCard : ENat.card (ConnectedComponents ↥((U : Set ℂ) ∩ f ⁻¹' frontier Ω)) =
      (t.card : ℕ∞) :=
    (connectedComponents_card_eq_of_homeomorph (Homeomorph.setCongr hP)).trans
      (connectedComponents_card_finite_disjoint_closed_family t
        (fun C hCt => (hTJ C hCt).isClosed) (fun C hCt => (hTJ C hCt).isConnected) hTD)
  have hrCard : ENat.card (ConnectedComponents ↥(frontier A)) = (r.card : ℕ∞) :=
    (connectedComponents_card_eq_of_homeomorph (Homeomorph.setCongr hAr)).trans
      (connectedComponents_card_finite_disjoint_closed_family r
        (fun C hCr => (hTJ C (hrt hCr)).isClosed)
        (fun C hCr => (hTJ C (hrt hCr)).isConnected)
        (fun C hCr D hDr hne => hTD C (hrt hCr) D (hrt hDr) hne))
  refine ⟨d, hdpos, hd, ?_⟩
  calc
    ENat.card (ConnectedComponents ↥(frontier A)) = (r.card : ℕ∞) := hrCard
    _ ≤ (t.card : ℕ∞) := by exact_mod_cast Finset.card_le_card hrt
    _ ≤ ((d * s.card : ℕ) : ℕ∞) := htCard ▸ hfull

end MCWDClassification
