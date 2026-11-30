module
public import MCWDClassification.NoncriticalAnalyticBoundaryImages

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Actual compact regular noncritical source-boundary regions admit a
CONSTRUCTED finite compact conformal-fragment cover and a derived finite
target overlay. No source atlas, fragment cover, intersection alternative
or target-edge germ is supplied as a hypothesis. -/
theorem exists_compact_noncritical_boundary_fragment_overlay
    {f : ℂ → ℂ} {C K : Set ℂ} (hK : IsCompact K) (hKC : K ⊆ frontier C)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K, deriv f p ≠ 0)
    (hreg : ∀ p ∈ K, FunctionTheory.HasRegularAnalyticArcAt (frontier C) p) :
    ∃ (s : Finset K) (q : K → OpenPartialHomeomorph ℂ ℂ) (r : K → ℝ),
      (∀ a : K, 0 < r a ∧ a.val ∈ (q a).source ∧
        closedBall a.val (r a) ⊆ (q a).source ∧ (q a : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q a) (q a).source ∧ AnalyticOnNhd ℂ (q a).symm (q a).target) ∧
      K = ⋃ a ∈ s, K ∩ closedBall a.val (r a) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ f '' K ∧
        ∀ a b : s, ∀ y,
          y ∈ (f '' (K ∩ closedBall a.val.val (r a.val))) ∩
            (f '' (K ∩ closedBall b.val.val (r b.val))) → y ∉ E →
          ∀ᶠ z in 𝓝 y, z ∈ f '' (frontier C ∩ (q a.val).source) ↔
            z ∈ f '' (frontier C ∩ (q b.val).source) := by
  classical
  have hcharts : ∀ a : K, ∃ q : OpenPartialHomeomorph ℂ ℂ,
      a.val ∈ q.source ∧ (q : ℂ → ℂ) = f ∧
      AnalyticOnNhd ℂ q q.source ∧ AnalyticOnNhd ℂ q.symm q.target := by
    intro a
    have hfa : AnalyticOnNhd ℂ f {a.val} := by
      intro p hp
      simpa only [mem_singleton_iff.mp hp] using hf a.val a.property
    have hi : InjOn f {a.val} := by
      intro p hp w hw _
      exact (mem_singleton_iff.mp hp).trans (mem_singleton_iff.mp hw).symm
    have hda : ∀ p ∈ ({a.val} : Set ℂ), deriv f p ≠ 0 := by
      intro p hp
      simpa only [mem_singleton_iff.mp hp] using hd a.val a.property
    obtain ⟨q, haq, hqf, hqa, hqi⟩ :=
      FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
        isCompact_singleton hfa hi hda
    exact ⟨q, haq (mem_singleton a.val), hqf, hqa, hqi⟩
  choose q hpq hqf hqa hqi using hcharts
  have hrad : ∀ a : K, ∃ r : ℝ, 0 < r ∧ closedBall a.val r ⊆ (q a).source := by
    intro a
    obtain ⟨R, hR, hRB⟩ := Metric.isOpen_iff.mp (q a).open_source a.val (hpq a)
    exact ⟨R / 2, half_pos hR, (closedBall_subset_ball (half_lt_self hR)).trans hRB⟩
  choose r hr hclosed using hrad
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun a : K => ball a.val (r a))
    (fun _ => isOpen_ball) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩)
  have hcover : K = ⋃ a ∈ s, K ∩ closedBall a.val (r a) := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨a, has, hpa⟩ := mem_iUnion₂.mp (hs hp)
      exact mem_iUnion₂.mpr ⟨a, has, hp, ball_subset_closedBall hpa⟩
    · exact iUnion₂_subset (fun a _ => inter_subset_left)
  obtain ⟨E, hE, hEs, hcommon⟩ := finite_compact_conformal_boundary_fragments_overlay
    (fun a : s => K ∩ closedBall a.val.val (r a.val)) (fun a : s => q a.val)
    (fun a => hK.inter (isCompact_closedBall a.val.val (r a.val)))
    (fun _ p hp => hKC hp.1) (fun a p hp => hclosed a.val hp.2)
    (fun a => hqf a.val) (fun a => hqa a.val) (fun a => hqi a.val)
    (fun _ p hp => hreg p hp.1)
  refine ⟨s, q, r, (fun a => ⟨hr a, hpq a, hclosed a, hqf a, hqa a, hqi a⟩), hcover,
    E, hE, ?_, hcommon⟩
  intro y hy
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hEs hy)
  exact image_mono inter_subset_left ha

end MCWDClassification

