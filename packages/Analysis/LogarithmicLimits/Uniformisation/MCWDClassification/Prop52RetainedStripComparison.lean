module
public import MCWDClassification.Prop52TwoEndpointStripAction
public import MCWDClassification.GivenCoordinateFullness
public import MCWDClassification.GeometricLimitNondiscrete
public import MCWDClassification.HarmonicAffineFromRegularPoint

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces InnerProductSpace
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The explicit two-endpoint strip coordinate has the FULL real
translation action of the same retained limit group. Nondiscreteness is
derived from actual small deck returns, rather than added as an input. -/
theorem prop52_retained_group_full_strip_action
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩}) :
    let φ : ℂ → ℂ := boundaryStrip p (boundaryCayley p (q : ℂ)).re
    (∀ η : H, ∃ t : ℝ, ∀ a : unitDisc, φ (η.val.val a) = φ a + (t : ℂ)) ∧
      ∀ t : ℝ, ∃ η : H, ∀ a : unitDisc, φ (η.val.val a) = φ a + (t : ℂ) := by
  let x := (boundaryCayley p (q : ℂ)).re
  let φ := boundaryStrip p x
  have htrans : ∀ η : H, ∃ t : ℝ, ∀ a : unitDisc, φ (η.val.val a) = φ a + (t : ℂ) := by
    intro η
    by_cases hη : η = 1
    · subst η
      exact ⟨0, fun a => by simp⟩
    · have hfree := P.limit_deck_fixed_point_free H hgeom η.val η.property
        (fun h => hη (Subtype.ext h))
      have hσval : σ.val ≠ 1 := fun h => hσ (Subtype.ext h)
      have hpfix : (⟨p, by simp⟩ : ClosedDisc) ∈ discBoundaryFixedPoints σ.val := by
        rw [hfixed]; exact mem_insert _ _
      have hqfix : (⟨q, by simp⟩ : ClosedDisc) ∈ discBoundaryFixedPoints σ.val := by
        rw [hfixed]; exact mem_insert_of_mem _ (mem_singleton _)
      have hpη := discBoundaryFixedPoints_subset_of_commute σ.val η.val hσval hfree
        (A.prop52_retained_limit_commute σ η) hpfix
      have hqη := discBoundaryFixedPoints_subset_of_commute σ.val η.val hσval hfree
        (A.prop52_retained_limit_commute σ η) hqfix
      exact prop52_strip_translation_of_two_fixed_endpoints η.val p q hpq
        (congrArg (fun v : ClosedDisc => (v : ℂ)) hpη.2)
        (congrArg (fun v : ClosedDisc => (v : ℂ)) hqη.2)
  refine ⟨htrans, ?_⟩
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  have hn : ¬ DiscreteTopology H := geometric_limit_not_discrete J H hlim
    (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff)))
    A.deck A.deck_nonidentity A.deck_limit
  exact full_translation_action_in_given_coordinates H (translationStrip Real.pi)
    φ (boundaryStripInv p x) (analyticOnNhd_boundaryStrip p x)
    (analyticOnNhd_boundaryStripInv p x) (boundaryStrip_mapsTo p x)
    (boundaryStripInv_mapsTo p x) (fun a ha => boundaryStripInv_boundaryStrip p x ha)
    (fun w hw => boundaryStrip_boundaryStripInv p x hw)
    (fun t w hw => by simpa [translationStrip] using hw) htrans hn


/-- Compare the limiting explicit strip coordinate with the SAME retained
holomorphic coordinate that defines the harmonic potentials. The affine
relation is derived from full group orbits and harmonic rigidity. -/
theorem prop52_retained_harmonic_coordinate_affine_in_strip_height
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩}) :
    ∃ α β : ℝ, ∀ a : unitDisc,
      (c a).im = α * (boundaryStrip p (boundaryCayley p (q : ℂ)).re a).im + β := by
  let x := (boundaryCayley p (q : ℂ)).re
  let φ := boundaryStrip p x
  obtain ⟨ht, hf⟩ := A.prop52_retained_group_full_strip_action hgeom σ hσ p q hpq hfixed
  have hi : Injective (fun a : unitDisc => φ a) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (boundaryStripInv p x) hab
    simpa only [φ, boundaryStripInv_boundaryStrip p x a.property,
      boundaryStripInv_boundaryStrip p x b.property] using h
  have hu : HarmonicOnNhd (fun a : ℂ => (φ a).im) (ball 0 1) := by
    intro a ha
    exact (analyticOnNhd_boundaryStrip p x a ha).harmonicAt_im
  have hv : HarmonicOnNhd (fun a : ℂ => (planeExtension c a).im) (ball 0 1) := by
    intro a ha
    exact (((planeExtension_differentiableOn hc).analyticOnNhd isOpen_ball) a ha).harmonicAt_im
  have hnon : ∃ a ∈ ball (0 : ℂ) 1, ∃ b ∈ ball (0 : ℂ) 1, (φ a).im ≠ (φ b).im := by
    let w₁ : ℂ := ⟨0, Real.pi / 3⟩
    let w₂ : ℂ := ⟨0, 2 * Real.pi / 3⟩
    have hw₁ : w₁ ∈ translationStrip Real.pi := by
      change 0 < Real.pi / 3 ∧ Real.pi / 3 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    have hw₂ : w₂ ∈ translationStrip Real.pi := by
      change 0 < 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    refine ⟨boundaryStripInv p x w₁, boundaryStripInv_mapsTo p x hw₁,
      boundaryStripInv p x w₂, boundaryStripInv_mapsTo p x hw₂, ?_⟩
    dsimp [φ]
    rw [boundaryStrip_boundaryStripInv p x hw₁, boundaryStrip_boundaryStripInv p x hw₂]
    change Real.pi / 3 ≠ 2 * Real.pi / 3
    linarith [Real.pi_pos]
  obtain ⟨α, β, hαβ⟩ := affine_relation_of_nonconstant_harmonic_levels
    (fun a : ℂ => (φ a).im) (fun a : ℂ => (planeExtension c a).im)
    (ball 0 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hu hv hnon (by
      intro a ha b hb hab
      let aD : unitDisc := ⟨a, ha⟩
      let bD : unitDisc := ⟨b, hb⟩
      have hlevel : (φ aD).im = (φ bD).im := hab
      obtain ⟨η, hη⟩ := (imaginary_eq_iff_translation_orbit H
        (fun a : unitDisc => φ a) hi ht hf aD bD).mp hlevel
      obtain ⟨t, htrans⟩ := A.translations η.val η.property
      have h := congrArg Complex.im (htrans aD)
      rw [A.coordinate_eq, A.coordinate_eq, hη] at h
      rw [show planeExtension c a = c aD from planeExtension_coe c aD,
        show planeExtension c b = c bD from planeExtension_coe c bD]
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using h.symm)
  exact ⟨α, β, fun a => by simpa only [planeExtension_coe] using hαβ a.property⟩
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
