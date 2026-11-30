module
public import MCWDClassification.RegularAnalyticArcIntersections
public import Mathlib.Topology.DiscreteSubset

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- On any actual compact carrier of regular intersections, the points
where the two analytic set germs do NOT agree form a finite set. The
carrier need not be either entire curve. -/
theorem compact_regular_intersections_finite_noncoincidence
    {K S T : Set ℂ} (hK : IsCompact K) (hKST : K ⊆ S ∩ T)
    (hSa : ∀ p ∈ K, FunctionTheory.HasRegularAnalyticArcAt S p)
    (hTa : ∀ p ∈ K, FunctionTheory.HasRegularAnalyticArcAt T p) :
    {p ∈ K | ¬ (∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ T)}.Finite := by
  let G : Set ℂ := {p | ∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ T}
  let E : Set ℂ := K \ G
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hE : IsCompact E := hK.diff hG
  change E.Finite
  apply hE.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  have hiso : ∀ᶠ z in 𝓝 p, z ∈ S ∩ T → z = p := by
    exact (regular_analytic_arcs_coincide_or_intersection_isolated
      (hSa p hp.1) (hTa p hp.1)).resolve_left hp.2
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hiso
  refine ⟨V, hVo, ?_⟩
  ext z
  constructor
  · rintro ⟨hzV, hzE⟩
    exact mem_singleton_iff.mpr (hV hzV (hKST hzE.1))
  · intro hzp
    obtain rfl := mem_singleton_iff.mp hzp
    exact ⟨hpV, hp⟩

/-- In particular, two compact regular analytic curves have only finitely
many noncoincident intersection germs. -/
theorem compact_regular_analytic_arcs_finite_noncoincidence
    {S T : Set ℂ} (hS : IsCompact S) (hT : IsCompact T)
    (hSa : ∀ p ∈ S, FunctionTheory.HasRegularAnalyticArcAt S p)
    (hTa : ∀ p ∈ T, FunctionTheory.HasRegularAnalyticArcAt T p) :
    {p ∈ S ∩ T | ¬ (∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ T)}.Finite :=
  compact_regular_intersections_finite_noncoincidence (hS.inter hT) subset_rfl
    (fun p hp => hSa p hp.1) (fun p hp => hTa p hp.2)

/-- A finite family of genuine regular analytic germs through a point has
one actual open neighbourhood on which each pair either agrees exactly
or meets only at the marked point. The neighbourhood and alternatives
are derived from analytic identity, rather than supplied as overlay data. -/
theorem finite_regular_analytic_germs_common_neighbourhood
    {ι : Type*} [Fintype ι] (S : ι → Set ℂ) (p : ℂ)
    (hS : ∀ i, FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      ∀ i j, (∀ z ∈ U, z ∈ S i ↔ z ∈ S j) ∨
        (∀ z ∈ U, z ∈ S i ∩ S j → z = p) := by
  classical
  have hd : ∀ i j, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      ((∀ z ∈ U, z ∈ S i ↔ z ∈ S j) ∨
        (∀ z ∈ U, z ∈ S i ∩ S j → z = p)) := by
    intro i j
    rcases regular_analytic_arcs_coincide_or_intersection_isolated (hS i) (hS j) with heq | hiso
    · obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp heq
      exact ⟨U, hUo, hpU, Or.inl hU⟩
    · obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp hiso
      exact ⟨U, hUo, hpU, Or.inr hU⟩
  choose U hUo hpU hU using hd
  refine ⟨⋂ i, ⋂ j, U i j, isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (hUo i)), ?_, ?_⟩
  · exact mem_iInter.mpr (fun i => mem_iInter.mpr (hpU i))
  · intro i j
    have hsub : (⋂ k, ⋂ l, U k l) ⊆ U i j := fun _ hz => mem_iInter.mp (mem_iInter.mp hz i) j
    rcases hU i j with heq | hiso
    · exact Or.inl (fun z hz => heq z (hsub hz))
    · exact Or.inr (fun z hz => hiso z (hsub hz))

/-- Away from the one marked value, all incident curves in the derived
finite local overlay have the same germ. This is the geometric input for
aligning the separately named boundary-side contributions. -/
theorem finite_regular_analytic_germs_incident_coincidence
    {ι : Type*} [Fintype ι] (S : ι → Set ℂ) (p : ℂ)
    (hS : ∀ i, FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, z ≠ p → ∀ i j, z ∈ S i → z ∈ S j →
        ∀ᶠ w in 𝓝 z, w ∈ S i ↔ w ∈ S j := by
  obtain ⟨U, hUo, hpU, hU⟩ := finite_regular_analytic_germs_common_neighbourhood S p hS
  refine ⟨U, hUo, hpU, ?_⟩
  intro z hz hzp i j hzi hzj
  rcases hU i j with heq | hiso
  · filter_upwards [hUo.mem_nhds hz] with w hw
    exact heq w hw
  · exact (hzp (hiso z hz ⟨hzi, hzj⟩)).elim

/-- Compact fragments lying in genuine regular analytic curves have a
finite global overlay exception set. Endpoints of the fragments are
allowed: regularity concerns the extending actual curves, not the
truncated fragment. Away from the derived finite set, every pair of
incident fragments has the same extending curve germ. -/
theorem finite_compact_analytic_fragments_overlay
    {ι : Type*} [Fintype ι] (K S : ι → Set ℂ)
    (hK : ∀ i, IsCompact (K i)) (hKS : ∀ i, K i ⊆ S i)
    (hS : ∀ i, ∀ p ∈ K i, FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∃ E : Set ℂ, E.Finite ∧ E ⊆ ⋃ i, K i ∧
      ∀ i j p, p ∈ K i ∩ K j → p ∉ E →
        ∀ᶠ z in 𝓝 p, z ∈ S i ↔ z ∈ S j := by
  classical
  let D := fun i j => {p ∈ K i ∩ K j |
    ¬ (∀ᶠ z in 𝓝 p, z ∈ S i ↔ z ∈ S j)}
  have hD : ∀ i j, (D i j).Finite := by
    intro i j
    apply compact_regular_intersections_finite_noncoincidence ((hK i).inter (hK j))
      (fun p hp => ⟨hKS i hp.1, hKS j hp.2⟩)
      (fun p hp => hS i p hp.1) (fun p hp => hS j p hp.2)
  refine ⟨⋃ i, ⋃ j, D i j, Set.finite_iUnion (fun i => Set.finite_iUnion (hD i)), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨j, hpD⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, hpD.1.1⟩
  · intro i j p hp hpe
    by_contra hbad
    exact hpe (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hp, hbad⟩⟩)
end MCWDClassification




