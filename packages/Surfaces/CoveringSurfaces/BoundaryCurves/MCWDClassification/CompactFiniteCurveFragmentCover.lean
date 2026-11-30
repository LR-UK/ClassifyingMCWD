module
public import MCWDClassification.CompactNoncriticalBoundaryFragmentCover

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- Construct a finite compact chart-fragment cover from actual analytic
noncritical compact-source data, before selecting any boundary curves. -/
theorem exists_compact_conformal_chart_fragment_cover
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K, deriv f p ≠ 0) :
    ∃ (s : Finset K) (q : K → OpenPartialHomeomorph ℂ ℂ) (r : K → ℝ),
      (∀ a : K, 0 < r a ∧ a.val ∈ (q a).source ∧
        closedBall a.val (r a) ⊆ (q a).source ∧ (q a : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q a) (q a).source ∧ AnalyticOnNhd ℂ (q a).symm (q a).target) ∧
      K = ⋃ a ∈ s, K ∩ closedBall a.val (r a) := by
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
  exact ⟨s, q, r, (fun a => ⟨hr a, hpq a, hclosed a, hqf a, hqa a, hqi a⟩), hcover⟩

/-- A finite family of genuine extending analytic curves covers the
actual compact source. Compactness and the actual map construct finite
compact fragments in conformal charts, INCLUDING boundary corners where
several extending curves meet. Their finite target-overlay exceptions are
derived; no fragment cover or intersection certificate is a premise. -/
theorem exists_compact_finite_curve_fragment_overlay
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hd : ∀ p ∈ K, deriv f p ≠ 0)
    (S : ι → Set ℂ) (hcover : K ⊆ ⋃ i, S i)
    (hKS : ∀ i, IsCompact (K ∩ S i))
    (hreg : ∀ i, ∀ p ∈ K ∩ S i, FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∃ (s : Finset K) (q : K → OpenPartialHomeomorph ℂ ℂ) (r : K → ℝ),
      (∀ a : K, 0 < r a ∧ a.val ∈ (q a).source ∧
        closedBall a.val (r a) ⊆ (q a).source ∧ (q a : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q a) (q a).source ∧ AnalyticOnNhd ℂ (q a).symm (q a).target) ∧
      K = ⋃ a : s × ι, (K ∩ S a.2) ∩ closedBall a.1.val.val (r a.1.val) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ f '' K ∧
        ∀ a b : s × ι, ∀ y,
          y ∈ (f '' ((K ∩ S a.2) ∩ closedBall a.1.val.val (r a.1.val))) ∩
            (f '' ((K ∩ S b.2) ∩ closedBall b.1.val.val (r b.1.val))) → y ∉ E →
          ∀ᶠ z in 𝓝 y, z ∈ f '' (S a.2 ∩ (q a.1.val).source) ↔
            z ∈ f '' (S b.2 ∩ (q b.1.val).source) := by
  classical
  obtain ⟨s, q, r, hq, hballs⟩ := exists_compact_conformal_chart_fragment_cover hK hf hd
  let M := fun a : s × ι => (K ∩ S a.2) ∩ closedBall a.1.val.val (r a.1.val)
  let G := fun a : s × ι => f '' (S a.2 ∩ (q a.1.val).source)
  have hMcompact (a : s × ι) : IsCompact (M a) :=
    (hKS a.2).inter (isCompact_closedBall a.1.val.val (r a.1.val))
  have hMq (a : s × ι) : M a ⊆ (q a.1.val).source := fun _ hp => (hq a.1.val).2.2.1 hp.2
  have hMcover : K = ⋃ a : s × ι, M a := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨a, has, hpK, hpB⟩ := mem_iUnion₂.mp (hballs ▸ hp)
      obtain ⟨i, hpS⟩ := mem_iUnion.mp (hcover hp)
      exact mem_iUnion.mpr ⟨(⟨a, has⟩, i), ⟨⟨hpK, hpS⟩, hpB⟩⟩
    · exact iUnion_subset (fun a => fun _ hp => hp.1.1)
  have hcompact (a : s × ι) : IsCompact (f '' M a) := by
    rw [← (hq a.1.val).2.2.2.1]
    exact (hMcompact a).image_of_continuousOn ((q a.1.val).continuousOn.mono (hMq a))
  have hsub (a : s × ι) : f '' M a ⊆ G a :=
    image_mono (fun p hp => ⟨hp.1.2, hMq a hp⟩)
  have hregular (a : s × ι) : ∀ y ∈ f '' M a, FunctionTheory.HasRegularAnalyticArcAt (G a) y := by
    rintro y ⟨p, hp, rfl⟩
    have hh := hasRegularAnalyticArcAt_image_conformal_chart (q a.1.val) (hMq a hp)
      (hq a.1.val).2.2.2.2.1 (hq a.1.val).2.2.2.2.2 (hreg a.2 p hp.1)
    simpa only [G, (hq a.1.val).2.2.2.1] using hh
  obtain ⟨E, hE, hEs, hcommon⟩ := finite_compact_analytic_fragments_overlay
    (fun a => f '' M a) G hcompact hsub hregular
  refine ⟨s, q, r, hq, hMcover, E, hE, ?_, hcommon⟩
  intro y hy
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hEs hy)
  exact image_mono (fun _ hp => hp.1.1) ha

end MCWDClassification
