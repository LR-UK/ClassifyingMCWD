module
public import MCWDClassification.Prop52ParabolicCayleyAction
public import MCWDClassification.Prop52AffineHalflineNormalization

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces InnerProductSpace
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The SAME retained parabolic limit group has the full real translation
action in its actual boundary Cayley coordinate. -/
theorem prop52_retained_group_full_halfPlane_action
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩}) :
    (∀ η : H, ∃ t : ℝ, ∀ a : unitDisc, boundaryCayley p (η.val.val a) = boundaryCayley p a + (t : ℂ)) ∧
      ∀ t : ℝ, ∃ η : H, ∀ a : unitDisc, boundaryCayley p (η.val.val a) = boundaryCayley p a + (t : ℂ) := by
  have hfreeσ := P.limit_deck_fixed_point_free H hgeom σ.val σ.property (fun h => hσ (Subtype.ext h))
  have htrans : ∀ η : H, ∃ t : ℝ, ∀ a : unitDisc,
      boundaryCayley p (η.val.val a) = boundaryCayley p a + (t : ℂ) := by
    intro η
    by_cases hη : η = 1
    · subst η
      exact ⟨0, fun a => by simp⟩
    · have hfreeη := P.limit_deck_fixed_point_free H hgeom η.val η.property (fun h => hη (Subtype.ext h))
      have hset : discBoundaryFixedPoints η.val = {⟨p, by simp⟩} :=
        (discBoundaryFixedPoints_eq_of_commute η.val σ.val hfreeη hfreeσ
          (A.prop52_retained_limit_commute η σ)).trans hfixed
      exact prop52_singleton_boundary_fixed_cayley_translation η.val p hset
  refine ⟨htrans, ?_⟩
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) := fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  have hn : ¬ DiscreteTopology H := geometric_limit_not_discrete J H hlim
    (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff))) A.deck A.deck_nonidentity A.deck_limit
  exact full_translation_action_in_given_coordinates H translationHalfPlane
    (boundaryCayley p) (boundaryCayleyInv p) (analyticOnNhd_boundaryCayley p)
    (analyticOnNhd_boundaryCayleyInv p) (boundaryCayley_mapsTo p) (boundaryCayleyInv_mapsTo p)
    (fun a ha => boundaryCayleyInv_boundaryCayley p ha) (fun w hw => boundaryCayley_boundaryCayleyInv p hw)
    (fun t w hw => by simpa [translationHalfPlane] using hw) htrans hn

/-- The paper's checked harmonic rigidity compares the same retained
holomorphic potential with the actual parabolic Cayley height. -/
theorem prop52_retained_harmonic_coordinate_affine_in_halfPlane_height
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩}) :
    ∃ α β : ℝ, ∀ a : unitDisc, (c a).im = α * (boundaryCayley p a).im + β := by
  obtain ⟨ht, hf⟩ := A.prop52_retained_group_full_halfPlane_action hgeom σ hσ p hfixed
  have hi : Injective (fun a : unitDisc => boundaryCayley p a) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (boundaryCayleyInv p) hab
    simpa only [boundaryCayleyInv_boundaryCayley p a.property,
      boundaryCayleyInv_boundaryCayley p b.property] using h
  have hu : HarmonicOnNhd (fun a : ℂ => (boundaryCayley p a).im) (ball 0 1) :=
    fun a ha => (analyticOnNhd_boundaryCayley p a ha).harmonicAt_im
  have hv : HarmonicOnNhd (fun a : ℂ => (planeExtension c a).im) (ball 0 1) :=
    fun a ha => (((planeExtension_differentiableOn hc).analyticOnNhd isOpen_ball) a ha).harmonicAt_im
  have hw₁ : Complex.I ∈ translationHalfPlane := by simp [translationHalfPlane]
  have hw₂ : 2 * Complex.I ∈ translationHalfPlane := by norm_num [translationHalfPlane]
  have hnon : ∃ a ∈ ball (0 : ℂ) 1, ∃ b ∈ ball (0 : ℂ) 1,
      (boundaryCayley p a).im ≠ (boundaryCayley p b).im := by
    refine ⟨boundaryCayleyInv p Complex.I, boundaryCayleyInv_mapsTo p hw₁,
      boundaryCayleyInv p (2 * Complex.I), boundaryCayleyInv_mapsTo p hw₂, ?_⟩
    rw [boundaryCayley_boundaryCayleyInv p hw₁, boundaryCayley_boundaryCayleyInv p hw₂]
    norm_num
  obtain ⟨α, β, hαβ⟩ := affine_relation_of_nonconstant_harmonic_levels
    (fun a : ℂ => (boundaryCayley p a).im) (fun a : ℂ => (planeExtension c a).im)
    (ball 0 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hu hv hnon (by
      intro a ha b hb hab
      let aD : unitDisc := ⟨a, ha⟩
      let bD : unitDisc := ⟨b, hb⟩
      obtain ⟨η, hη⟩ := (imaginary_eq_iff_translation_orbit H
        (fun a : unitDisc => boundaryCayley p a) hi ht hf aD bD).mp hab
      obtain ⟨t, htrans⟩ := A.translations η.val η.property
      have h := congrArg Complex.im (htrans aD)
      rw [A.coordinate_eq, A.coordinate_eq, hη] at h
      rw [show planeExtension c a = c aD from planeExtension_coe c aD,
        show planeExtension c b = c bD from planeExtension_coe c bD]
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using h.symm)
  exact ⟨α, β, fun a => by simpa only [planeExtension_coe] using hαβ a.property⟩

/-- The actual half-plane full range fixes the affine normalization, so
the limiting imaginary part equals the SAME retained harmonic ratio. -/
theorem prop52_retained_normalized_halfPlane_height_match
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩}) :
    ∀ a : unitDisc, (boundaryCayley p a - Complex.I).im = (c a).im / (c discZero).im - 1 := by
  obtain ⟨α, β, hαβ⟩ := A.prop52_retained_harmonic_coordinate_affine_in_halfPlane_height hc hgeom σ hσ p hfixed
  have hpos : ∀ t : ℝ, 0 < t → 0 < α * t + β := by
    intro t ht
    let w : ℂ := ⟨0, t⟩
    have hw : w ∈ translationHalfPlane := ht
    let a : unitDisc := ⟨boundaryCayleyInv p w, boundaryCayleyInv_mapsTo p hw⟩
    have hrel := hαβ a
    change (c a).im = α * (boundaryCayley p (boundaryCayleyInv p w)).im + β at hrel
    rw [boundaryCayley_boundaryCayleyInv p hw] at hrel
    rw [← hrel]
    exact A.prop52_coordinate_im_pos a
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ α * t + β < ε := by
    intro ε hε
    obtain ⟨a, ha⟩ := A.prop52_retained_imaginary_values_approach_zero ε hε
    refine ⟨(boundaryCayley p a).im, boundaryCayley_mapsTo p a.property, ?_⟩
    rw [← hαβ a]
    exact ha
  obtain ⟨hα, hβ⟩ := prop52_positive_affine_halfline_normalization α β hpos hsmall
  have hca (a : unitDisc) : (c a).im = α * (boundaryCayley p a).im := by simpa only [hβ, add_zero] using hαβ a
  have hI : boundaryCayley p discZero = Complex.I := by
    change boundaryCayley p 0 = Complex.I
    simp [boundaryCayley, RiemannDynamics.cayleyToHalfPlane]
  intro a
  rw [hca a, hca discZero, mul_div_mul_left _ _ hα.ne', hI]
  simp only [Complex.sub_im, Complex.I_im, div_one]

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
