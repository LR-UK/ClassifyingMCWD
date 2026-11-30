module
public import MCWDClassification.ClosedTopologicalDiscs
public import MCWDClassification.ComplexJordanExtension
public import MCWDClassification.CircleRealNonembedding
public import MCWDClassification.PuncturedRadialCircle

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A closed-disc embedding has the filled Jordan disc as its image.
The boundary normalisation is the existing Jordan–Schoenflies theorem;
the only filling argument is the elementary real-covering obstruction to
extending a circle through a punctured disc. -/
theorem IsClosedTopologicalDisc.exists_ambient_normalization {A : Set ℂ}
    (hA : IsClosedTopologicalDisc A) :
    ∃ F : ℂ ≃ₜ ℂ, F '' A = closedBall (0 : ℂ) 1 := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hA
  let X := closedBall (0 : ℂ) r
  let b := (TauCeti.sphereCircleHomeomorph 0 hr).symm
  let s : Circle → X := fun c => ⟨b c, sphere_subset_closedBall (b c).property⟩
  have hs : Continuous s := (continuous_subtype_val.comp b.continuous).subtype_mk _
  have his : Injective s := by
    intro c d h
    have H : ((s c : X) : ℂ) = ((s d : X) : ℂ) :=
      congrArg (fun z : X => (z : ℂ)) h
    exact b.injective (Subtype.ext H)
  let t : Circle → ℂ := fun c => (e (s c) : ℂ)
  have ht : Continuous t := continuous_subtype_val.comp (e.continuous.comp hs)
  have hit : Injective t := fun c d h => his (e.injective (Subtype.ext h))
  let T := (ht.isClosedEmbedding hit).isEmbedding.toHomeomorph
  have hC : TauCeti.IsJordanCurve (range t) := TauCeti.isJordanCurve_iff.mpr ⟨T.symm⟩
  let u : Circle ≃ₜ sphere (0 : ℂ) 1 := Homeomorph.refl _
  obtain ⟨F, hF⟩ := exists_complex_jordan_extension hC
    (TauCeti.isJordanCurve_sphere 0 zero_lt_one) (T.symm.trans u)
  have hboundary : ∀ c, F (t c) = (c : ℂ) := by
    intro c
    have H := hF (T c)
    change F (T c) = (((u (T.symm (T c))) : sphere (0 : ℂ) 1) : ℂ) at H
    rw [T.symm_apply_apply] at H
    change F (T c) = (c : ℂ) at H
    simpa only [T, Topology.IsEmbedding.toHomeomorph_apply_coe] using H

  let g : X → ℂ := fun x => F (e x)
  have hg : Continuous g := F.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hig : Injective g := fun x y h => e.injective (Subtype.ext (F.injective h))
  have hgb : ∀ c, g (s c) = (c : ℂ) := hboundary
  have hs_range : ∀ x : X, ‖(x : ℂ)‖ = r → ∃ c, s c = x := by
    intro x hx
    let w : sphere (0 : ℂ) r := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    refine ⟨b.symm w, ?_⟩
    apply Subtype.ext
    change (b (b.symm w) : ℂ) = (x : ℂ)
    exact congrArg (fun z : sphere (0 : ℂ) r => (z : ℂ)) (b.apply_symm_apply w)
  have hball : ball (0 : ℂ) 1 ⊆ range g := by
    intro q hq
    by_contra hqr
    let f : X → Circle := fun x => puncturedRadialCircle q
      ⟨g x, fun h => hqr ⟨x, h⟩⟩
    have hf : Continuous f := (continuous_puncturedRadialCircle q).comp
      (hg.subtype_mk _)
    have hfi : Injective (f ∘ s) := by
      intro c d h
      apply Circle.coe_injective
      apply radial_direction_injOn_unitSphere (mem_ball_zero_iff.mp hq)
        c.property d.property
      have H := congrArg (fun z : Circle => (z : ℂ)) h
      change ‖g (s c) - q‖⁻¹ • (g (s c) - q) =
        ‖g (s d) - q‖⁻¹ • (g (s d) - q) at H
      simpa only [hgb] using H
    let : ContractibleSpace X := (convex_closedBall (0 : ℂ) r).contractibleSpace
      ⟨0, mem_closedBall_self hr.le⟩
    let : LocallyPathConnectedSpace X := (convex_closedBall (0 : ℂ) r).locallyPathConnectedSpace
    exact no_circle_embedding_through_simplyConnected f s hf hs hfi
  have hballclosed : closedBall (0 : ℂ) 1 ⊆ range g := by
    intro q hq
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hq) with hq' | hq'
    · exact hball (mem_ball_zero_iff.mpr hq')
    · let c : Circle := ⟨q, mem_sphere_zero_iff_norm.mpr hq'⟩
      exact ⟨s c, hgb c⟩
  have hnonboundary : ∀ x : X, ‖(x : ℂ)‖ < r → ‖g x‖ ≠ 1 := by
    intro x hx heq
    let c : Circle := ⟨g x, mem_sphere_zero_iff_norm.mpr heq⟩
    have he : x = s c := hig (hgb c).symm
    have hn : ‖((s c : X) : ℂ)‖ = r := mem_sphere_zero_iff_norm.mp (b c).property
    rw [← he] at hn
    linarith
  obtain ⟨x0, hx0⟩ := hball (mem_ball_self zero_lt_one)
  have hx0in : ‖(x0 : ℂ)‖ < r := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp x0.property)
    intro he
    obtain ⟨c, hc⟩ := hs_range x0 he
    have h := hgb c
    rw [hc, hx0] at h
    have := congrArg norm h
    simp at this
  let j : ball (0 : ℂ) r → X := fun z => ⟨z, ball_subset_closedBall z.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hinner : ∀ x : X, ‖(x : ℂ)‖ < r → ‖g x‖ < 1 := by
    intro x hx
    by_contra hnot
    have hgt : 1 < ‖g x‖ := lt_of_le_of_ne (le_of_not_gt hnot) (hnonboundary x hx).symm
    let a : ball (0 : ℂ) r := ⟨x0, mem_ball_zero_iff.mpr hx0in⟩
    let b' : ball (0 : ℂ) r := ⟨x, mem_ball_zero_iff.mpr hx⟩
    let : PreconnectedSpace (ball (0 : ℂ) r) := Subtype.preconnectedSpace isPreconnected_ball
    have hcont : Continuous (fun z : ball (0 : ℂ) r => ‖g (j z)‖) := (hg.comp hj).norm
    obtain ⟨z, hz⟩ := intermediate_value_univ a b' hcont
      (show 1 ∈ Icc ‖g (j a)‖ ‖g (j b')‖ from ⟨by simp [j, a, hx0], hgt.le⟩)
    exact hnonboundary (j z) (mem_ball_zero_iff.mp z.property) hz
  have hrange : range g = closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm ?_ hballclosed
    rintro q ⟨x, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp x.property) with hx | hx
    · exact mem_closedBall_zero_iff.mpr (hinner x hx).le
    · obtain ⟨c, hc⟩ := hs_range x hx
      rw [← hc, hgb]
      exact sphere_subset_closedBall c.property
  refine ⟨F, ?_⟩
  rw [← hrange]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    exact ⟨z, by change F (e z) = F x; rw [hz]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e x, (e x).property, rfl⟩

end MCWDClassification
