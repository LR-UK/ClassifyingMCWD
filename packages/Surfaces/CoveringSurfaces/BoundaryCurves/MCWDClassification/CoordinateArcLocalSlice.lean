module
public import MCWDClassification.RegularLeafPlaques
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/--Source: source/MCWD.pdf.                       
                                                                          
                                           -/
theorem real_arc_image_mem_nhds
    (f : ℝ → ℝ) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    f '' Icc a b ∈ 𝓝 (f t) := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  rcases hf.strictMonoOn_of_injOn_Icc' hab hi with hm | hm
  · exact Filter.mem_of_superset
      (Ioo_mem_nhds (hm ha htc ht.1) (hm htc hb ht.2))
      (fun y hy => intermediate_value_Icc hab hf ⟨hy.1.le, hy.2.le⟩)
  · exact Filter.mem_of_superset
      (Ioo_mem_nhds (hm htc hb ht.2) (hm ha htc ht.1))
      (fun y hy => intermediate_value_Icc' hab hf ⟨hy.1.le, hy.2.le⟩)

/-- In an injective complex coordinate, an injective continuous arc of
constant imaginary coordinate contains a local level slice at each interior
point. Endpoint gluing and the global whole-leaf conclusion are separate. -/
theorem coordinate_arc_contains_local_level_slice
    {X : Type*} [TopologicalSpace X]
    (q : X → ℂ) (U : Set X) (hU : IsOpen U)
    (hq : ContinuousOn q U) (hqi : InjOn q U)
    (α : ℝ → X) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hα : ContinuousOn α (Icc a b)) (hαi : InjOn α (Icc a b))
    (hαU : MapsTo α (Icc a b) U)
    (hlevel : ∀ s ∈ Icc a b, (q (α s)).im = (q (α t)).im) :
    ∃ V : Set X, IsOpen V ∧ α t ∈ V ∧ V ⊆ U ∧
      {x | (q x).im = (q (α t)).im} ∩ V ⊆ α '' Icc a b := by
  let f : ℝ → ℝ := fun s => (q (α s)).re
  have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hf : ContinuousOn f (Icc a b) :=
    Complex.continuous_re.continuousOn.comp (hq.comp hα hαU) (mapsTo_univ _ _)
  have hfi : InjOn f (Icc a b) := by
    intro s hs v hv heq
    apply hαi hs hv
    apply hqi (hαU hs) (hαU hv)
    apply Complex.ext
    · exact heq
    · exact (hlevel s hs).trans (hlevel v hv).symm
  obtain ⟨W, hWsub, hWo, htW⟩ := mem_nhds_iff.mp (real_arc_image_mem_nhds f ht hf hfi)
  let V : Set X := U ∩ (fun x => (q x).re) ⁻¹' W
  have hqr : ContinuousOn (fun x => (q x).re) U :=
    Complex.continuous_re.comp_continuousOn hq
  refine ⟨V, hqr.isOpen_inter_preimage hU hWo, ⟨hαU htc, htW⟩,
    inter_subset_left, ?_⟩
  rintro x ⟨hxlevel, hxU, hxW⟩
  obtain ⟨s, hs, heq⟩ := hWsub hxW
  refine ⟨s, hs, hqi (hαU hs) hxU ?_⟩
  apply Complex.ext
  · exact heq
  · exact (hlevel s hs).trans hxlevel.symm

end MCWDClassification
