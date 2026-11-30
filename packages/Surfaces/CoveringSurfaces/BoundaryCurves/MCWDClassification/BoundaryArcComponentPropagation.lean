module
public import MCWDClassification.ComponentFrontierExactGerm
public import MCWDClassification.JordanCurveAxisCharts
public import TauCeti.Topology.JordanCurve.Separation
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Component-frontier membership propagates along a connected boundary
member using charts ONLY on that member. No charts are required on the
rest of the frontier (where a cut may have endpoint branches/corners). -/
theorem connected_boundary_member_subset_component_frontier_of_axis
    {F B : Set ℂ} (hF : IsOpen F) (hB : IsConnected B)
    (haxis : ∀ p ∈ B,∃ q : OpenPartialHomeomorph ℂ ℂ,
      p ∈ q.source ∧ q p = 0 ∧ ∀ w ∈ q.source,w ∈ frontier F ↔ (q w).re = 0)
    (x : ℂ) (hmeet : (B ∩ frontier (connectedComponentIn F x)).Nonempty) :
    B ⊆ frontier (connectedComponentIn F x) := by
  have hBF : B ⊆ frontier F := by
    intro p hp
    obtain ⟨q,hpq,hq0,hqa⟩ := haxis p hp
    exact (hqa p hpq).mpr (by rw [hq0];rfl)
  let S : Set B := (Subtype.val : B → ℂ) ⁻¹' frontier (connectedComponentIn F x)
  have hclosed : IsClosed S := isClosed_frontier.preimage continuous_subtype_val
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨q,hpq,hq0,hqa⟩ := haxis p p.property
    have hg := frontier_connectedComponentIn_eventually_eq_of_axis hF x hp q hpq hq0 hqa
    have hgB : ∀ᶠ y : B in 𝓝 p,
        (y : ℂ) ∈ frontier (connectedComponentIn F x) ↔ (y : ℂ) ∈ frontier F :=
      continuous_subtype_val.continuousAt.eventually hg
    change ∀ᶠ y : B in 𝓝 p,(y : ℂ) ∈ frontier (connectedComponentIn F x)
    filter_upwards [hgB] with y hy
    exact hy.mpr (hBF y.property)
  obtain ⟨a,haB,haF⟩ := hmeet
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB.isPreconnected
  have heq : S = univ := by
    rcases isClopen_iff.mp (show IsClopen S from ⟨hclosed,hopen⟩) with he | he
    · have haS : (⟨a,haB⟩ : B) ∈ S := haF
      rw [he] at haS
      exact False.elim haS
    · exact he
  intro p hp
  exact (show (⟨p,hp⟩ : B) ∈ S from heq.symm ▸ mem_univ _)

/-- An ACTUAL finite-Jordan target boundary member minus its unique cut
endpoint belongs to the frontier of any cut-domain component it meets.
All ambient charts of frontier(Ω\P) are DERIVED from the original finite
Jordan frontier and closed cut. This is boundary propagation, not an
assumed nonseparation or global q-cut conclusion. -/
theorem jordan_boundary_minus_cut_endpoint_component_frontier
    {Ω P : Set ℂ} (hΩ : IsOpen Ω) (hP : IsClosed P)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {C : Set ℂ} (hC : C ∈ s) (p : ℂ) (hCP : C ∩ P ⊆ {p})
    (x : ℂ) (hmeet : ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty) :
    C \ {p} ⊆ frontier (connectedComponentIn (Ω \ P) x) := by
  apply connected_boundary_member_subset_component_frontier_of_axis
    (hΩ.sdiff hP) ((hJ C hC).isPathConnected_sdiff_singleton p).isConnected
    (x := x) (hmeet := hmeet)
  intro y hy
  have hyfront : y ∈ ⋃ D ∈ s,D := mem_iUnion₂.mpr ⟨C,hC,hy.1⟩
  obtain ⟨q,hyq,hq0,hqa⟩ := exists_finite_jordan_family_axis_coordinate s hJ hdis hyfront
  have hyP : y ∉ P := fun hp => hy.2 (hCP ⟨hy.1,hp⟩)
  have hqaF : ∀ w ∈ q.source,w ∈ frontier Ω ↔ (q w).re = 0 := by
    intro w hw
    rw [hfront]
    exact hqa w hw
  exact exists_axis_coordinate_frontier_inter_open hP.isOpen_compl hyP q hyq hq0 hqaF

end MCWDClassification
