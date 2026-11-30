module
public import MCWDClassification.HolomorphicRegularInjectiveCover
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Disjointed

@[expose] public section
noncomputable section
open Set Function MeasureTheory
namespace MCWDClassification

/-- Disjointify the constructed actual countable open inverse cover using
Mathlib's disjointed sequence. The regular source is partitioned into
measurable injective pieces; no injective-piece partition is assumed. -/
theorem exists_measurable_injective_partition_of_holomorphic_regular_set
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∃ A : ℕ → Set ℂ,
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n, A n ⊆ {z ∈ U | deriv f z ≠ 0}) ∧
      (∀ n, InjOn f (A n)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ n, A n) = {z ∈ U | deriv f z ≠ 0} := by
  classical
  obtain ⟨Q,hcount,hcover,hinj⟩ :=
    exists_countable_injective_open_cover_of_holomorphic_regular_set hU hf
  rcases eq_empty_or_nonempty Q with hQ | hQ
  · rw [hQ] at hcover
    simp only [mem_empty_iff_false,iUnion_of_empty] at hcover
    refine ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ => empty_subset _,
      fun _ => injOn_empty _,?_,?_⟩
    · intro i j hij
      exact disjoint_bot_left
    · simpa only [iUnion_empty] using hcover
  · obtain ⟨q,hq⟩ := hcount.exists_eq_range hQ
    have hqQ (n : ℕ) : q n ∈ Q := hq.symm ▸ mem_range_self n
    let O : ℕ → Set ℂ := fun n => (q n : Set ℂ)
    have hOcover : (⋃ n, O n) = {z ∈ U | deriv f z ≠ 0} := by
      rw [←hcover]
      ext z
      constructor
      · intro hz
        obtain ⟨n,hn⟩ := mem_iUnion.mp hz
        exact mem_iUnion₂.mpr ⟨q n,hqQ n,hn⟩
      · intro hz
        obtain ⟨V,hV,hzV⟩ := mem_iUnion₂.mp hz
        obtain ⟨n,rfl⟩ := hq ▸ hV
        exact mem_iUnion.mpr ⟨n,hzV⟩
    have hsub (n : ℕ) : O n ⊆ {z ∈ U | deriv f z ≠ 0} := by
      intro z hz
      rw [←hOcover]
      exact mem_iUnion.mpr ⟨n,hz⟩
    refine ⟨disjointed O,MeasurableSet.disjointed (fun n => (q n).isOpen.measurableSet),
      fun n => (disjointed_le O n).trans (hsub n),
      fun n => (hinj (q n) (hqQ n)).mono (disjointed_le O n),
      disjoint_disjointed O,?_⟩
    exact iUnion_disjointed.trans hOcover
end MCWDClassification