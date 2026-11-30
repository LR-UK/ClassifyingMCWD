module
public import MCWDClassification.CoordinateArcLocalSlice

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Consecutive translates of a nondegenerate real joining arc cover a
neighbourhood of their common endpoint. This supplies the endpoint part
of the local closed-leaf argument (original lines 915--918). -/
theorem translated_real_arc_union_mem_nhds
    (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : f a ≠ f b) :
    (f '' Icc a b ∪ (fun s => f s + (f b - f a)) '' Icc a b) ∈ 𝓝 (f b) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply Filter.mem_of_superset (Ioo_mem_nhds hlt (show f b < f b + (f b - f a) by linarith))
    intro y hy
    by_cases h : y ≤ f b
    · exact Or.inl (intermediate_value_Icc hab hf ⟨hy.1.le, h⟩)
    · right
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hf
        (show y - (f b - f a) ∈ Icc (f a) (f b) by constructor <;> linarith [hy.2])
      exact ⟨s, hs, by dsimp; linarith⟩
  · apply Filter.mem_of_superset (Ioo_mem_nhds
      (show f b + (f b - f a) < f b by linarith) hgt)
    intro y hy
    by_cases h : f b ≤ y
    · exact Or.inl (intermediate_value_Icc' hab hf ⟨h, hy.2.le⟩)
    · right
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hab hf
        (show y - (f b - f a) ∈ Icc (f b) (f a) by constructor <;> linarith [hy.1])
      exact ⟨s, hs, by dsimp; linarith⟩

/-- An arc and its coordinate-translation image contain a local level
slice at their joined endpoint. No global simplicity or leaf exhaustion
is asserted by this local statement. -/
theorem translated_coordinate_arc_contains_join_slice
    {X : Type*} [TopologicalSpace X]
    (q : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hq : ContinuousOn q U) (hqi : InjOn q U)
    (α : ℝ → X) (e : X → X) {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b))
    (hαU : MapsTo α (Icc a b) U) (heαU : MapsTo (e ∘ α) (Icc a b) U)
    (hne : (q (α a)).re ≠ (q (α b)).re)
    (hlevel : ∀ s ∈ Icc a b, (q (α s)).im = (q (α b)).im)
    (htrans : ∀ s ∈ Icc a b, q (e (α s)) = q (α s) +
      (((q (α b)).re - (q (α a)).re : ℝ) : ℂ)) :
    ∃ V : Set X, IsOpen V ∧ α b ∈ V ∧ V ⊆ U ∧
      {x | (q x).im = (q (α b)).im} ∩ V ⊆
        α '' Icc a b ∪ (e ∘ α) '' Icc a b := by
  let f : ℝ → ℝ := fun s => (q (α s)).re
  have hf : ContinuousOn f (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (hq.comp hα hαU)
  obtain ⟨W, hWsub, hWo, hbW⟩ := mem_nhds_iff.mp
    (translated_real_arc_union_mem_nhds f hab hf hne)
  have hqr := Complex.continuous_re.comp_continuousOn hq
  refine ⟨U ∩ (fun x => (q x).re) ⁻¹' W,
    hqr.isOpen_inter_preimage hU hWo, ⟨hαU ⟨hab, le_rfl⟩, hbW⟩,
    inter_subset_left, ?_⟩
  rintro x ⟨hxlevel, hxU, hxW⟩
  rcases hWsub hxW with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
  · left
    refine ⟨s, hs, hqi (hαU hs) hxU ?_⟩
    exact Complex.ext heq ((hlevel s hs).trans hxlevel.symm)
  · right
    refine ⟨s, hs, hqi (heαU hs) hxU ?_⟩
    change q (e (α s)) = q x
    rw [htrans s hs]
    apply Complex.ext
    · simpa [f] using heq
    · simpa using (hlevel s hs).trans hxlevel.symm

end MCWDClassification
