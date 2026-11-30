module
public import MCWDClassification.Prop52ParabolicNormalizedGeometry

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The actual parabolic-limit candidate at one stage is a full normalized
half-plane or strip coordinate. Once antipodal pairs are excluded (eventual
under endpoint coalescence), it has the SAME actual nonzero deck period. -/
theorem prop52_parabolic_stage_coordinate_geometry
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hne : γ ≠ 1) (a b : Circle)
    (hpair : discBoundaryFixedPoints γ.val = {⟨a, by simp⟩, ⟨b, by simp⟩})
    (hcentre : (boundaryCayley a (b : ℂ)).re ≤ 0) :
    let x := (boundaryCayley a (b : ℂ)).re
    let ε := -x⁻¹
    let f : ℂ → ℂ := fun z => if ε = 0 then boundaryCayley a z - Complex.I else
      (boundaryStrip a x z - boundaryStrip a x 0) / ((boundaryStrip a x 0).im : ℂ)
    (AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ((f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
        ∃ height : ℝ, 0 < height ∧ f '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
    (∀ z : unitDisc, f z = if ε = 0 then boundaryCayley a z - Complex.I else
      (Complex.log (1 + (ε : ℂ) * boundaryCayley a z) -
        Complex.log (1 + (ε : ℂ) * Complex.I)) /
        ((Complex.log (1 + (ε : ℂ) * Complex.I)).im : ℂ)) ∧
    ((a : ℂ) + (b : ℂ) ≠ 0 → ∃ t : ℝ, t ≠ 0 ∧ ∀ z : unitDisc,
      f (γ.val.val z) = f z + (t : ℂ)) := by
  let x := (boundaryCayley a (b : ℂ)).re
  let ε := -x⁻¹
  let f : ℂ → ℂ := fun z => if ε = 0 then boundaryCayley a z - Complex.I else
    (boundaryStrip a x z - boundaryStrip a x 0) / ((boundaryStrip a x 0).im : ℂ)
  change
    (AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ((f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
        ∃ height : ℝ, 0 < height ∧ f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
    (∀ z : unitDisc, f z = if ε = 0 then boundaryCayley a z - Complex.I else
      (Complex.log (1 + (ε : ℂ) * boundaryCayley a z) - Complex.log (1 + (ε : ℂ) * Complex.I)) /
        ((Complex.log (1 + (ε : ℂ) * Complex.I)).im : ℂ)) ∧
    ((a : ℂ) + (b : ℂ) ≠ 0 → ∃ t : ℝ, t ≠ 0 ∧ ∀ z : unitDisc,
      f (γ.val.val z) = f z + (t : ℂ))
  by_cases heps : ε = 0
  · obtain ⟨hfa, hfi, hfz, hfm⟩ := prop52_normalized_halfPlane_geometry a
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by simpa only [f, ite_eq_left heps] using hfa,
        by simpa only [f, ite_eq_left heps] using hfi,
        by simpa only [f, ite_eq_left heps] using hfz,
        Or.inl (by simpa only [f, ite_eq_left heps] using hfm)⟩
    · intro z
      simp only [f, ite_eq_left heps]
    · intro hsum
      have hx0 : x = 0 := inv_eq_zero.mp (neg_eq_zero.mp heps)
      have hC0 : boundaryCayley a (b : ℂ) = 0 := by
        apply Complex.ext
        · exact hx0
        · exact prop52_boundaryCayley_boundary_im_zero a b
      have hdiv := hC0
      rw [prop52_boundary_cayley_pair_formula] at hdiv
      have hnum : Complex.I * ((a : ℂ) + (b : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsum
      have hab : a = b := Subtype.ext (sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_left hnum))
      have hsingle : discBoundaryFixedPoints γ.val = {(⟨a, by simp⟩ : ClosedDisc)} := by
        rw [hpair, ← hab]
        exact insert_eq_of_mem (mem_singleton _)
      obtain ⟨t, htne, ht⟩ := prop52_normalized_halfPlane_deck_translation p γ hne a hsingle
      exact ⟨t, htne, fun z => by simpa only [f, ite_eq_left heps] using ht z⟩
  · obtain ⟨hfa, hfi, hfz, height, hheight, hfm⟩ := prop52_normalized_strip_geometry a x
    have hε : 0 < ε := lt_of_le_of_ne (neg_nonneg.mpr (inv_nonpos.mpr hcentre)) (Ne.symm heps)
    have hxid : -ε⁻¹ = x := by dsimp [ε]; simp
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by simpa only [f, ite_eq_right heps] using hfa,
        by simpa only [f, ite_eq_right heps] using hfi,
        by simpa only [f, ite_eq_right heps] using hfz,
        Or.inr ⟨height, hheight, by simpa only [f, ite_eq_right heps] using hfm⟩⟩
    · intro z
      have h := prop52_positive_scale_log_eq_normalized_strip a ε hε z
      rw [hxid] at h
      simpa only [f, ite_eq_right heps] using h.symm
    · intro _
      have hab : a ≠ b := by
        intro h
        have hx0 : x = 0 := by dsimp [x]; rw [h, prop52_boundary_cayley_pair_formula]; simp
        exact heps (by dsimp [ε]; rw [hx0]; simp)
      have haf : (⟨a, by simp⟩ : ClosedDisc) ∈ discBoundaryFixedPoints γ.val := by rw [hpair]; exact mem_insert _ _
      have hbf : (⟨b, by simp⟩ : ClosedDisc) ∈ discBoundaryFixedPoints γ.val := by rw [hpair]; exact mem_insert_of_mem _ (mem_singleton _)
      obtain ⟨t, htne, ht⟩ := prop52_normalized_strip_deck_translation p γ hne a b hab
        (congrArg (fun v : ClosedDisc => (v : ℂ)) haf.2)
        (congrArg (fun v : ClosedDisc => (v : ℂ)) hbf.2)
      exact ⟨t, htne, fun z => by simpa only [f, ite_eq_right heps] using ht z⟩

end MCWDClassification
