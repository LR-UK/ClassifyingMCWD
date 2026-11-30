module
public import MCWDClassification.CompactCurveWholeLeaf

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Assemble interior coverage, the deck-translated endpoint join and
compactness to identify the projected joining arc with its whole level
component (original lines 915--918). The coordinate and projection data
are explicit; simplicity and the system-level construction remain separate. -/
theorem projected_translation_arc_eq_levelComponent
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (π : X → Y) (hπc : Continuous π) (hπo : IsOpenMap π)
    (e : X → X) (hπe : ∀ x, π (e x) = π x)
    (u : Y → ℝ) (q : X → ℂ) (hu : ∀ x, u (π x) = (q x).im)
    (U : Set X) (hU : IsOpen U) (hq : ContinuousOn q U) (hqi : InjOn q U)
    (α : ℝ → X) {a b : ℝ} (hab : a < b)
    (hα : ContinuousOn α (Icc a b)) (hαi : InjOn α (Icc a b))
    (hαU : MapsTo α (Icc a b) U) (heαU : MapsTo (e ∘ α) (Icc a b) U)
    (hend : e (α a) = α b)
    (hlevel : ∀ s ∈ Icc a b, (q (α s)).im = (q (α b)).im)
    (htrans : ∀ s ∈ Icc a b, q (e (α s)) = q (α s) +
      (((q (α b)).re - (q (α a)).re : ℝ) : ℂ)) :
    π '' (α '' Icc a b) = levelComponent u (π (α b)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hne : (q (α a)).re ≠ (q (α b)).re := by
    intro heq
    exact hab.ne (hαi ha hb (hqi (hαU ha) (hαU hb)
      (Complex.ext heq (hlevel a ha))))
  have hends : π (α a) = π (α b) := by rw [← hend, hπe]
  have hj : ∃ W : Set Y, IsOpen W ∧ π (α b) ∈ W ∧
      {y | u y = u (π (α b))} ∩ W ⊆ π '' (α '' Icc a b) := by
    obtain ⟨V, hVo, hbV, _, hslice⟩ :=
      translated_coordinate_arc_contains_join_slice q U hU hq hqi α e hab.le
        hα hαU heαU hne hlevel htrans
    apply projected_join_contains_local_level_slice π hπo e hπe u q hu
      (α '' Icc a b) V (α b) hVo hbV
    simpa only [image_image, Function.comp_def] using hslice
  let c : Icc a b → Y := fun s => π (α s)
  have hc : Continuous c := hπc.comp hα.domRestrict
  have hrange : range c = π '' (α '' Icc a b) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨α s, ⟨s, s.property, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rw [← hrange]
  apply compact_curve_eq_levelComponent c hc (⟨b, hb⟩ : Icc a b) u
  · intro s
    exact (hu _).trans ((hlevel s s.property).trans (hu _).symm)
  · intro s
    change ∃ W : Set Y, IsOpen W ∧ π (α s) ∈ W ∧
      {y | u y = u (π (α s))} ∩ W ⊆ range c
    rw [hrange]
    by_cases hsa : (s : ℝ) = a
    · simpa only [hsa, hends] using hj
    by_cases hsb : (s : ℝ) = b
    · simpa only [hsb] using hj
    have hst : (s : ℝ) ∈ Ioo a b :=
      ⟨lt_of_le_of_ne s.property.1 (Ne.symm hsa), lt_of_le_of_ne s.property.2 hsb⟩
    obtain ⟨V, hVo, hsV, _, hslice⟩ :=
      coordinate_arc_contains_local_level_slice q U hU hq hqi α hst hα hαi hαU
        (fun v hv => (hlevel v hv).trans (hlevel s s.property).symm)
    apply projected_join_contains_local_level_slice π hπo e hπe u q hu
      (α '' Icc a b) V (α s) hVo hsV
    exact hslice.trans subset_union_left

end MCWDClassification

