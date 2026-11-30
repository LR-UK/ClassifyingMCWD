module
public import MCWDClassification.Prop52ActualEnclosingAnnuli

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- A compact retained rectangle around c(0) is derived from the actual full
strip/half-plane image. Its centre need not have real part0. -/
theorem prop52_exists_retained_rectangle_around_zero
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ (S : Set ℂ) (a b l r : ℝ), IsCompact S ∧ Convex ℝ S ∧ S ⊆ A.domain ∧
      a < b ∧ l < r ∧
      interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r} ∧
      c discZero ∈ interior S := by
  have hc0 : c discZero ∈ A.domain := by
    rw [← A.coordinate_eq discZero]
    exact A.forward_maps discZero.property
  have hbounds : ∃ l r : ℝ, l < (c discZero).im ∧ (c discZero).im < r ∧
      {w : ℂ | l ≤ w.im ∧ w.im ≤ r} ⊆ A.domain := by
    rcases A.domain_model with hd | ⟨height, hd⟩
    · rw [hd] at hc0
      have hpos : 0 < (c discZero).im := hc0
      refine ⟨(c discZero).im / 2, (c discZero).im + 1, by linarith, by linarith, ?_⟩
      intro w hw
      rw [hd]
      change 0 < w.im
      exact (half_pos hpos).trans_le hw.1
    · rw [hd] at hc0
      have hpos : 0 < (c discZero).im ∧ (c discZero).im < height := hc0
      refine ⟨(c discZero).im / 2, ((c discZero).im + height) / 2,
        by linarith [hpos.1], by linarith [hpos.2], ?_⟩
      intro w hw
      rw [hd]
      change 0 < w.im ∧ w.im < height
      exact ⟨(half_pos hpos.1).trans_le hw.1, hw.2.trans_lt (by linarith [hpos.2])⟩
  obtain ⟨l, r, hl, hr, hband⟩ := hbounds
  let a := (c discZero).re - 1
  let b := (c discZero).re + 1
  let S : Set ℂ := Icc a b ×ℂ Icc l r
  have hcompact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hconvex : Convex ℝ S :=
    ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
      ((convex_halfSpace_im_ge l).inter (convex_halfSpace_im_le r))
  have hsub : S ⊆ A.domain := fun w hw => hband ⟨hw.2.1, hw.2.2⟩
  have hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r} := by
    rw [show S = Icc a b ×ℂ Icc l r from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc]
    ext w
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨S, a, b, l, r, hcompact, hconvex, hsub, ?_, hl.trans hr, hrect, ?_⟩
  · dsimp [a, b]
    linarith
  · rw [hrect]
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith, hl, hr⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The actual system constructs enclosing conformal annuli through the
marked orbit and its SAME fundamental Jordan curves, with modulus tending
to infinity. No rectangle, annulus, containment or modulus assumption remains. -/
theorem exists_actual_enclosing_annuli
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)),
      (∀ᶠ n in atTop, IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
        F.orbit z (n + A.cutoff) ∈ B n ∧
        range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ⊆ B n) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S⟩ :=
    A.prop52_exists_retained_rectangle_around_zero
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  exact ⟨B, hB.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩), hmod⟩

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

