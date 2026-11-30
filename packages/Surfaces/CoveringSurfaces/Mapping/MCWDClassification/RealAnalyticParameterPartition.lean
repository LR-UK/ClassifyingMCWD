module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.Disjointed

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
namespace MCWDClassification

/-- Genuine analytic noncritical REAL parameter maps have a CONSTRUCTED
countable inverse-chart cover. No inverse atlas or injective cover is an
extra hypothesis. -/
theorem exists_countable_real_analytic_parameter_cover
    {h : ℝ → ℝ} {S : Set ℝ} (hh : AnalyticOnNhd ℝ h S)
    (hd : ∀ t ∈ S, deriv h t ≠ 0) :
    ∃ Q : Set (OpenPartialHomeomorph ℝ ℝ), Q.Countable ∧
      S ⊆ ⋃ q ∈ Q, q.source ∧ ∀ q ∈ Q, (q : ℝ → ℝ) = h := by
  classical
  have hlocal : ∀ t : S, ∃ q : OpenPartialHomeomorph ℝ ℝ,
      t.val ∈ q.source ∧ (q : ℝ → ℝ) = h := by
    intro t
    have H := (hh t.val t.property).hasStrictDerivAt.hasStrictFDerivAt_equiv (hd t.val t.property)
    exact ⟨H.toOpenPartialHomeomorph h, H.mem_toOpenPartialHomeomorph_source, rfl⟩
  choose q htq hq using hlocal
  have hcover : S ⊆ ⋃ t : S, (q t).source :=
    fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, htq ⟨t, ht⟩⟩
  obtain ⟨T, hT, hTc⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun t : S => (q t).source) (fun t => (q t).open_source) hcover
  refine ⟨q '' T, hT.image q, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, huT, htu⟩ := mem_iUnion₂.mp (hTc ht)
    exact mem_iUnion₂.mpr ⟨q u, mem_image_of_mem q huT, htu⟩
  · rintro a ⟨t, _, rfl⟩
    exact hq t

/-- The inverse charts and Mathlib disjointification construct an actual
countable measurable injective parameter partition. Measurability of each
image is derived from continuity and injectivity, not assumed. -/
theorem exists_measurable_real_analytic_parameter_partition
    {h : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hh : AnalyticOnNhd ℝ h S) (hd : ∀ t ∈ S, deriv h t ≠ 0) :
    ∃ A : ℕ → Set ℝ,
      (∀ n, MeasurableSet (A n)) ∧ (∀ n, A n ⊆ S) ∧
      (∀ n, InjOn h (A n)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ n, A n) = S ∧ ∀ n, MeasurableSet (h '' A n) := by
  classical
  rcases eq_empty_or_nonempty S with hSE | hSn
  · subst S
    refine ⟨fun _ => ∅, (fun _ => MeasurableSet.empty), (fun _ => subset_rfl),
      (fun _ => injOn_empty h), (fun _ _ _ => disjoint_bot_left), ?_, ?_⟩
    · simp
    · simp
  obtain ⟨Q, hQc, hcover, hQh⟩ := exists_countable_real_analytic_parameter_cover hh hd
  have hQn : Q.Nonempty := by
    obtain ⟨t, ht⟩ := hSn
    obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hcover ht)
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hQc.exists_eq_range hQn
  have hqQ (n : ℕ) : q n ∈ Q := hq.symm ▸ mem_range_self n
  let O : ℕ → Set ℝ := fun n => (q n).source
  let A : ℕ → Set ℝ := fun n => S ∩ disjointed O n
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    hS.inter (MeasurableSet.disjointed (fun n => (q n).open_source.measurableSet) n)
  have hAs (n : ℕ) : A n ⊆ S := inter_subset_left
  have hAO (n : ℕ) : A n ⊆ (q n).source :=
    inter_subset_right.trans (disjointed_le O n)
  have hAi (n : ℕ) : InjOn h (A n) := by
    rw [← hQh (q n) (hqQ n)]
    exact (q n).injOn.mono (hAO n)
  refine ⟨A, hAm, hAs, hAi, ?_, ?_, ?_⟩
  · intro i j hij
    exact (disjoint_disjointed O hij).mono inter_subset_right inter_subset_right
  · apply Subset.antisymm
    · exact iUnion_subset hAs
    · intro t ht
      obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hcover ht)
      obtain ⟨n, rfl⟩ := hq ▸ hu
      have htO : t ∈ ⋃ n, O n := mem_iUnion.mpr ⟨n, htu⟩
      rw [← iUnion_disjointed] at htO
      obtain ⟨m, htm⟩ := mem_iUnion.mp htO
      exact mem_iUnion.mpr ⟨m, ht, htm⟩
  · intro n
    apply (hAm n).image_of_continuousOn_injOn ?_ (hAi n)
    rw [← hQh (q n) (hqQ n)]
    exact (q n).continuousOn.mono (hAO n)

end MCWDClassification

