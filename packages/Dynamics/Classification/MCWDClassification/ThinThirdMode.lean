module
public import MCWDClassification.CoordinateModeSelection
public import MCWDClassification.CountableTransverseOrbitLevels
public import MCWDClassification.IdentifiedLeafSystemConstruction
public import MCWDClassification.ClosedDiscGroupOrbits
public import MCWDClassification.OrbitDistanceAlternatives
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The third mode in the thin eventually-isometric case: avoid the
contracting coordinate level and the countably many transverse levels
which can meet a fixed orbit at a finite time. -/
theorem exists_nonconstant_positive_limit_pair_of_thin_eventuallyIsometric
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y := by
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N, hN⟩ := hF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hf, hψ, hΨ, hr, hd, hrest⟩ :=
    P.exists_limit_group_geometry hnc
  have hnd : ¬ DiscreteTopology H := fun h => (hd.mp h) hthin
  obtain ⟨φ, C, L, hφ, hi, htrans, hfull, hC, hL, hclass⟩ :=
    P.exists_identified_leaf_distance_classification_of_commute G
      (fun n => (hG n).1) ht (fun n => (hG n).2.2.2.1)
      (fun n a => congrFun (hG n).2.2.2.2 a) H hg Ψ hΨ
      (fun n => (hG n).2.2.1)
      (fun e he a => P.limit_deck_fixed_point_free H hg e.val e.property
        (fun h => he (Subtype.ext h)) a)
      (P.limit_commute_of_essentiallyThin hnc hthin H hg) hnd
  have hreal (n : ℕ) (γ : discDeckGroup (P.cover n)) :
      ∃ t : ℝ, ∀ a, (φ (G n (γ.val.val a))).re = (φ (G n a)).re + t := by
    obtain ⟨t, ht⟩ := htrans (Ψ n γ)
    refine ⟨t, fun a => ?_⟩
    rw [hΨ n γ a, ht]
    simp
  let a : unitDisc := discZero
  let x : F.U 0 := (P.cover 0).projection a
  obtain ⟨S, hS, hlevels⟩ := P.countable_levels_of_eventually_same_transverse_leaf G φ
    (fun n b => congrFun (hG n).2.2.2.2 b) hreal L hL x
  obtain ⟨b, hbS, hbim⟩ := exists_disc_potential_point_avoiding_levels (φ ∘ G 0)
    (hφ.comp (hG 0).1) (coordinate_comp_nonconstant φ hi (G 0) (hG 0).2.2.1)
    S hS (φ (G 0 a)).im
  let y : F.U 0 := (P.cover 0).projection b
  have hzero : ¬ Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
    intro hz
    have hta := (hG 0).2.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a)
    have htb := (hG 0).2.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ b)
    obtain ⟨γ, hγ⟩ := (orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit F
      x y P.cover (fun n => liftedDiscIterate P.map 0 n a)
      (fun n => liftedDiscIterate P.map 0 n b) (G 0 a) (G 0 b)
      (fun n => P.lifted_orbit_projects n a) (fun n => P.lifted_orbit_projects n b)
      hta htb H hg).mp hz
    obtain ⟨t, hγφ⟩ := htrans γ
    have he := congrArg Complex.im (hγφ (G 0 b))
    rw [hγ] at he
    apply hbim
    simpa only [Function.comp_apply, Complex.add_im, Complex.ofReal_im, add_zero] using he.symm
  have hne : ¬ F.EventuallyCoincident x y := by
    intro he
    exact hzero (tendsto_const_nhds.congr'
      (he.eventually_distance_zero.mono (fun n hn => hn.symm)))
  have hnot : ¬ ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c := by
    intro he
    have hpos := (F.eventually_constant_distance_iff_positive_constant x y
      (fun n heq => hne ⟨n, heq⟩)).mp he
    have hleaf := ((hclass x y (fun n heq => hne ⟨n, heq⟩)).2.1 hF).mp hpos
    obtain ⟨n, hn⟩ := hleaf.exists
    exact hbS (hlevels n b hn)
  exact ⟨x, y, hne, F.orbitDistanceLimit x y,
    (F.orbitDistanceLimit_pos_iff_not_contracting x y).mpr hzero,
    F.orbitDistance_tendsto_limit x y,
    (F.not_eventually_constant_distance_iff_limit_lt x y).mp hnot⟩

end MCWDClassification.HyperbolicSystem
