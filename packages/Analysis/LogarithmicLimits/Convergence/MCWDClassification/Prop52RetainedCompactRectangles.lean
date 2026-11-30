module
public import MCWDClassification.Prop52CompactFullCoordinateEnclosures

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)}
open PreferredDiscLift.Prop52FullCoordinateData

/-- Exact limiting full-coordinate domain, in the SAME retained affine
normalization. This identifies compact height margins without an assumption. -/
theorem prop52_retained_target_affine_iff (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ζ : ℂ) :
    ζ ∈ (retainedPlaneChart A hc).target ↔ c discZero + ((c discZero).im : ℂ) * ζ ∈ A.domain := by
  constructor
  · intro hζ
    rw [← retainedDiscInverse_coordinate hc ζ hζ, ← A.coordinate_eq]
    exact A.forward_maps (retainedDiscInverse A hc ζ).property
  · intro hζ
    let w := c discZero + ((c discZero).im : ℂ) * ζ
    have hw : w ∈ A.domain := hζ
    have hinside := A.inverse_maps hw
    let a : unitDisc := ⟨A.inverse w, hinside⟩
    have hca : c a = w := by
      rw [← A.coordinate_eq]
      exact A.right_inverse w hw
    have hne : ((c discZero).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.prop52_coordinate_im_pos discZero).ne'
    have hcoord : retainedPlaneChart A hc (a : ℂ) = ζ := by
      rw [retainedPlaneChart_at_disc, hca]
      dsimp [w]
      field_simp
      ring
    have ha : (a : ℂ) ∈ (retainedPlaneChart A hc).source := by
      simpa only [retainedPlaneChart_source, unitDisc, TopologicalSpace.Opens.mem_mk] using a.property
    simpa only [hcoord] using (retainedPlaneChart A hc).map_source ha

/-- Construct one retained compact rectangle enclosing the affine image of
ANY compact limiting-coordinate set through0. Its strict height margins and
c(0) membership are proved from the actual full strip/half-plane image. -/
theorem prop52_retained_rectangle_for_compact_coordinates
    (A : AnnularCoordinateData P G H c) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K) :
    ∃ (S : Set ℂ) (a b l r : ℝ), IsCompact S ∧ Convex ℝ S ∧ S ⊆ A.domain ∧
      a < b ∧ l < r ∧
      interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r} ∧
      c discZero ∈ interior S ∧
      ∀ ζ ∈ K, c discZero + ((c discZero).im : ℂ) * ζ ∈ interior S := by
  let f : ℂ → ℂ := fun ζ => c discZero + ((c discZero).im : ℂ) * ζ
  have hf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  let L := f '' K
  have hL : IsCompact L := hK.image hf
  have hLn : L.Nonempty := ⟨f 0, mem_image_of_mem f h0K⟩
  have hLsub : L ⊆ A.domain := by
    rintro w ⟨ζ, hζ, rfl⟩
    exact (A.prop52_retained_target_affine_iff hc ζ).mp (hKt hζ)
  obtain ⟨xmin, hxmin, hminR⟩ := hL.exists_isMinOn hLn Complex.continuous_re.continuousOn
  obtain ⟨xmax, hxmax, hmaxR⟩ := hL.exists_isMaxOn hLn Complex.continuous_re.continuousOn
  obtain ⟨ymin, hymin, hminI⟩ := hL.exists_isMinOn hLn Complex.continuous_im.continuousOn
  obtain ⟨ymax, hymax, hmaxI⟩ := hL.exists_isMaxOn hLn Complex.continuous_im.continuousOn
  have hbounds : ∃ l r : ℝ, l < ymin.im ∧ ymax.im < r ∧
      {w : ℂ | l ≤ w.im ∧ w.im ≤ r} ⊆ A.domain := by
    rcases A.domain_model with hd | ⟨height, hd⟩
    · have hypos : 0 < ymin.im := by have hm := hLsub hymin; rw [hd] at hm; exact hm
      refine ⟨ymin.im / 2, ymax.im + 1, by linarith, by linarith, ?_⟩
      intro w hw
      rw [hd]
      exact (half_pos hypos).trans_le hw.1
    · have hypos : 0 < ymin.im := by have hm := hLsub hymin; rw [hd] at hm; exact hm.1
      have hyupper : ymax.im < height := by have hm := hLsub hymax; rw [hd] at hm; exact hm.2
      refine ⟨ymin.im / 2, (ymax.im + height) / 2, by linarith, by linarith, ?_⟩
      intro w hw
      rw [hd]
      exact ⟨(half_pos hypos).trans_le hw.1, hw.2.trans_lt (by linarith)⟩
  obtain ⟨l, r, hl, hr, hband⟩ := hbounds
  let a := xmin.re - 1
  let b := xmax.re + 1
  let S : Set ℂ := Icc a b ×ℂ Icc l r
  have hcompact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hconvex : Convex ℝ S := ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
    ((convex_halfSpace_im_ge l).inter (convex_halfSpace_im_le r))
  have hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r} := by
    rw [show S = Icc a b ×ℂ Icc l r from rfl, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    ext w
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  have hLinside : L ⊆ interior S := by
    intro w hw
    rw [hrect]
    have hmin : xmin.re ≤ w.re := hminR hw
    have hmax : w.re ≤ xmax.re := hmaxR hw
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith,
      hl.trans_le (hminI hw), (hmaxI hw).trans_lt hr⟩
  refine ⟨S, a, b, l, r, hcompact, hconvex, fun w hw => hband ⟨hw.2.1, hw.2.2⟩,
    ?_, ?_, hrect, ?_, fun ζ hζ => hLinside (mem_image_of_mem f hζ)⟩
  · have horder : xmin.re ≤ xmax.re := hminR hxmax
    dsimp [a, b]
    linarith
  · exact (hl.trans_le (hminI hymax)).trans hr
  · have h := hLinside (mem_image_of_mem f h0K)
    simpa only [f, mul_zero, add_zero] using h
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

