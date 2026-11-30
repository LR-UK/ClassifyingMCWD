module
public import MCWDClassification.CompactNoncriticalBoundaryFragmentCover
public import MCWDClassification.MeromorphicAnalyticBoundaryOverlay

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- On EVERY compact target region avoiding the derived finite critical
and corner values, an actual compact meromorphic source cut has a
CONSTRUCTED finite compact conformal-fragment cover and finite target
intersection/coincidence overlay. No fragment cover or target atlas is
assumed. This does not claim the geometry at the excluded values. -/
theorem exists_compact_regular_target_boundary_fragment_overlay
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (C : Set ℂ) (hC : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (T : Set ℂ) (hT : T.Finite)
    (hTreg : ∀ p ∈ frontier C, p ∉ T →
      FunctionTheory.HasRegularAnalyticArcAt (frontier C) p) :
    ∃ E₀ : Set ℂ, E₀.Finite ∧ f.representative '' T ⊆ E₀ ∧
      ∀ L : Set ℂ, IsCompact L → Disjoint L E₀ →
      let K := frontier C ∩ f.representative ⁻¹' L
    ∃ (s : Finset K) (q : K → OpenPartialHomeomorph ℂ ℂ) (r : K → ℝ),
      (∀ a : K, 0 < r a ∧ a.val ∈ (q a).source ∧
        closedBall a.val (r a) ⊆ (q a).source ∧ (q a : ℂ → ℂ) = (f.representative) ∧
        AnalyticOnNhd ℂ (q a) (q a).source ∧ AnalyticOnNhd ℂ (q a).symm (q a).target) ∧
      K = ⋃ a ∈ s, K ∩ closedBall a.val (r a) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ (f.representative) '' K ∧
        ∀ a b : s, ∀ y,
          y ∈ ((f.representative) '' (K ∩ closedBall a.val.val (r a.val))) ∩
            ((f.representative) '' (K ∩ closedBall b.val.val (r b.val))) → y ∉ E →
          ∀ᶠ z in 𝓝 y, z ∈ (f.representative) '' (frontier C ∩ (q a.val).source) ↔
            z ∈ (f.representative) '' (frontier C ∩ (q b.val).source) := by
  have hf : AnalyticOnNhd ℂ f.representative (closure C) :=
    f.analyticOnNhd_regularSet.mono hreg
  have hnc : ∀ p ∈ closure C, ¬ ∀ᶠ z in 𝓝 p, f.representative z = f.representative p :=
    fun p _ => f.not_eventually_const hn p
  have hcrit := FunctionTheory.finite_critical_points_of_locally_nonconstant hC hf hnc
  let Ecrit := f.representative '' {p ∈ closure C | deriv f.representative p = 0}
  refine ⟨Ecrit ∪ f.representative '' T,
    (hcrit.image f.representative).union (hT.image f.representative), subset_union_right, ?_⟩
  intro L hL hLE
  let K := frontier C ∩ f.representative ⁻¹' L
  have hfront : IsCompact (frontier C) :=
    hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hclosed : IsClosed K :=
    (hf.continuousOn.mono frontier_subset_closure).preimage_isClosed_of_isClosed
      isClosed_frontier hL.isClosed
  have hK : IsCompact K := hfront.of_isClosed_subset hclosed inter_subset_left
  apply MCWDClassification.exists_compact_noncritical_boundary_fragment_overlay
    hK inter_subset_left (hf.mono (fun _ hp => frontier_subset_closure hp.1))
  · intro p hp hdp
    exact Set.disjoint_left.mp hLE hp.2 (Or.inl ⟨p, ⟨frontier_subset_closure hp.1, hdp⟩, rfl⟩)
  · intro p hp
    apply hTreg p hp.1
    intro hpT
    exact Set.disjoint_left.mp hLE hp.2 (Or.inr ⟨p, hpT, rfl⟩)

end WanderingDynamics.PlaneMeromorphicMap
