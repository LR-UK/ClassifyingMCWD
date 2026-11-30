module
public import MCWDClassification.Section5RetainedNormalizedFamilyBridge
public import MCWDClassification.Section5AffineHeightNormalization
public import MCWDClassification.Prop52RetainedHarmonicNormalization
public import MCWDClassification.Prop52RetainedHalfPlaneComparison
public import MCWDClassification.DiscBoundaryFixedPointAlternatives

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Complex AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A full real translation action supplies a nonidentity group element. -/
theorem exists_nonidentity_of_full_translation_action
    (H : ClosedSubgroup DiscAut) (c : unitDisc → ℂ)
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) :
    ∃ σ : H, σ ≠ 1 := by
  obtain ⟨σ, hσ⟩ := hfull 1
  refine ⟨σ, ?_⟩
  intro hs
  have h : c discZero = c discZero + (1 : ℂ) := by simpa [hs] using hσ discZero
  have hz : (0 : ℂ) = 1 := add_left_cancel (show c discZero + 0 = c discZero + 1 by rw [add_zero]; exact h)
  exact zero_ne_one hz

/-- The SAME chosen harmonic family has an actual affine height formula in
either the standard half-plane or strip coordinate. Existing retained
coordinate comparisons determine the formula; neither an affine descent
relation for u nor a choice of fixed endpoints is assumed in the result. -/
theorem PreferredDiscLift.AnnularCoordinateData.affine_family_height_cases
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ))
    (u v : ∀ n, F.U n → ℝ)
    (hdesc : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im)
    (α β : ℝ) (hα : α ≠ 0) (hαβ : ∀ n x, v n x = α * u n x + β) :
    (∃ (p : Circle) (a b : ℝ), a ≠ 0 ∧ ∀ n x,
      u n ((P.cover n).projection x) = a * (boundaryCayley p (G n x)).im + b) ∨
    (∃ p q : Circle, p ≠ q ∧ ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x,
      u n ((P.cover n).projection x) =
        a * (boundaryStrip p (boundaryCayley p (q : ℂ)).re (G n x)).im + b) := by
  obtain ⟨σ, hσ⟩ := exists_nonidentity_of_full_translation_action H c hfull
  have hfree := P.limit_deck_fixed_point_free H hgeom σ.val σ.property
    (fun h => hσ (Subtype.ext h))
  rcases discBoundaryFixedPoints_singleton_or_pair σ.val hfree with ⟨p, hfix⟩ | ⟨p, q, hpq, hfix⟩
  · have hpf : p ∈ discBoundaryFixedPoints σ.val := by rw [hfix]; exact mem_singleton p
    let pC : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hpf.1⟩
    have hpC : (⟨pC, by simp⟩ : ClosedDisc) = p := Subtype.ext rfl
    have hfixC : discBoundaryFixedPoints σ.val = {⟨pC, by simp⟩} := by rw [hpC]; exact hfix
    let s := (c discZero).im
    have hs : 0 < s := A.prop52_coordinate_im_pos discZero
    have hcs (x : unitDisc) : (c x).im = s * (boundaryCayley pC x).im := by
      have h := A.prop52_retained_normalized_halfPlane_height_match hc hgeom σ hσ pC hfixC x
      simp only [Complex.sub_im, Complex.I_im] at h
      have hdiv : (c x).im / s = (boundaryCayley pC x).im := by linarith
      have hm := (div_eq_iff hs.ne').mp hdiv
      nlinarith
    refine Or.inl ⟨pC, s / α, (0 - β) / α, div_ne_zero hs.ne' hα, ?_⟩
    intro n x
    apply solve_affine_height α β s 0 _ _ hα
    rw [← hαβ n ((P.cover n).projection x), hdesc n x, hcs]
    ring
  · have hpf : p ∈ discBoundaryFixedPoints σ.val := by rw [hfix]; exact mem_insert _ _
    have hqf : q ∈ discBoundaryFixedPoints σ.val := by
      rw [hfix]; exact mem_insert_of_mem _ (mem_singleton _)
    let pC : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hpf.1⟩
    let qC : Circle := ⟨(q : ℂ), mem_sphere_zero_iff_norm.mpr hqf.1⟩
    have hpC : (⟨pC, by simp⟩ : ClosedDisc) = p := Subtype.ext rfl
    have hqC : (⟨qC, by simp⟩ : ClosedDisc) = q := Subtype.ext rfl
    have hpqC : pC ≠ qC := by
      intro h
      apply hpq
      apply Subtype.ext
      exact congrArg (fun a : Circle => (a : ℂ)) h
    have hfixC : discBoundaryFixedPoints σ.val = {⟨pC, by simp⟩, ⟨qC, by simp⟩} := by
      rw [hpC, hqC]
      exact hfix
    obtain ⟨s, hs, hform | hform⟩ := A.prop52_retained_strip_height_positive_or_reflected
      hc hgeom σ hσ pC qC hpqC hfixC
    · refine Or.inr ⟨pC, qC, hpqC, s / α, (0 - β) / α, div_ne_zero hs.ne' hα, ?_⟩
      intro n x
      apply solve_affine_height α β s 0 _ _ hα
      rw [← hαβ n ((P.cover n).projection x), hdesc n x, hform]
      ring
    · refine Or.inr ⟨pC, qC, hpqC, -s / α, (s * Real.pi - β) / α,
        div_ne_zero (neg_ne_zero.mpr hs.ne') hα, ?_⟩
      intro n x
      apply solve_affine_height α β (-s) (s * Real.pi) _ _ hα
      rw [← hαβ n ((P.cover n).projection x), hdesc n x, hform]
      ring

end MCWDClassification
