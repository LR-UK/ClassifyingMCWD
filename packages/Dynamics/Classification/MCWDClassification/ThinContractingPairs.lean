module
public import MCWDClassification.ThinSystemJordanCoordinates
public import MCWDClassification.DiscCoverRegularLeafCharts
public import MCWDClassification.CountableCoincidenceClasses
public import MCWDClassification.ClosedDiscGroupOrbits
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A nonconstant holomorphic potential on the disc has a regular point. -/
theorem exists_regular_disc_potential_point (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c) :
    ∃ a : unitDisc, deriv (planeExtension q) (a : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (planeExtension_differentiableOn hq)
    (fun a ha => h (⟨a, ha⟩ : unitDisc))
  exact hn ⟨c, fun a => by simpa only [planeExtension_coe] using hc a a.property⟩

/-- The contracting mode in the thin noncontracting case is realised by
an actual nonexceptional pair. Select a regular contracting-coordinate
leaf, exclude its countable coincidence class, and use the limit-group
orbit criterion for convergence to zero. -/
theorem HyperbolicSystem.exists_contracting_pair_of_thin_noncontracting
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G, H, c, D, u, hlim, hg, hc, hci, htrans, hfull, hleaf,
    hhol, hnc, hu, hrest⟩ := P.exists_eventually_jordan_descended_coordinates hF hthin
  let q : unitDisc → ℂ := c ∘ G 0
  obtain ⟨a, ha⟩ := exists_regular_disc_potential_point q (hhol 0) (hnc 0)
  have hq : AnalyticAt ℂ (planeExtension q) (a : ℂ) :=
    (planeExtension_differentiableOn (hhol 0)).analyticOnNhd isOpen_ball a a.property
  have hrel : ∀ b : unitDisc, u 0 ((P.cover 0).projection b) =
      (planeExtension q (b : ℂ)).im := by
    intro b
    rw [planeExtension_coe]
    exact hu 0 b
  obtain ⟨V, _, haV, W, hW, ⟨E⟩⟩ :=
    disc_cover_regular_leaf_real_chart (P.cover 0) (planeExtension q) (u 0) a hq ha hrel
  have hunc : ¬ (levelComponent (u 0) ((P.cover 0).projection a)).Countable := by
    intro hcount
    exact not_countable_of_open_real_chart
      (levelComponent (u 0) ((P.cover 0).projection a) ∩ V)
      ⟨(P.cover 0).projection a, mem_levelComponent _ _, haV⟩ W hW E
      (hcount.mono inter_subset_left)
  obtain ⟨y, hy, hne⟩ := F.exists_noncoincident_mem_of_uncountable
    ((P.cover 0).projection a) _ hunc
  obtain ⟨b, hb⟩ := (P.cover 0).surjective y
  refine ⟨(P.cover 0).projection a, y, hne, ?_⟩
  have him : (c (G 0 b)).im = (c (G 0 a)).im := by
    rw [← hu 0 b, ← hu 0 a, hb]
    exact levelComponent_subset (u 0) _ hy
  have horbit : ∃ γ : H, γ.val.val (G 0 b) = G 0 a :=
    (imaginary_eq_iff_translation_orbit H c hci htrans hfull (G 0 b) (G 0 a)).mp him
  have hta := (tendstoLocallyUniformlyOn_univ.mpr (hlim 0)).tendsto_at (mem_univ a)
  have htb := (tendstoLocallyUniformlyOn_univ.mpr (hlim 0)).tendsto_at (mem_univ b)
  apply (orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit F
    ((P.cover 0).projection a) y P.cover
    (fun n => liftedDiscIterate P.map 0 n a)
    (fun n => liftedDiscIterate P.map 0 n b) (G 0 a) (G 0 b)
    (fun n => P.lifted_orbit_projects n a)
    (fun n => by rw [← hb]; exact P.lifted_orbit_projects n b)
    hta htb H hg).mpr
  exact horbit

end MCWDClassification
