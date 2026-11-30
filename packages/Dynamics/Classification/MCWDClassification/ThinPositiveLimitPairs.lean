module
public import MCWDClassification.Sections.Section04Homomorphisms
public import MCWDClassification.TranslationContractionObstruction
public import MCWDClassification.ThickSemiContraction

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The translation-coordinate geometry of Lemma 4.3 provides a positive
limit pair in the thin noncontracting case. A nonconstant holomorphic
limit map cannot have its entire image in a single horizontal orbit. -/
theorem exists_positive_limit_pair_of_thin_noncontracting
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y)) := by
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hf, hψ, hΨ, hr, hd, hz, htrans, hi⟩ :=
    lemma_4_3 F z P hF
  have hn : ¬ DiscreteTopology H := fun h => (hd.mp h) hthin
  have hng : ¬ F.GloballyContracting := by
    rcases htrans hn with hh | ⟨height, _, hh⟩
    · exact P.not_globallyContracting_of_translation_limit (G 0) (hG 0).1
        (hG 0).2.2.1 (hG 0).2.2.2.1 H _ hh hg
    · exact P.not_globallyContracting_of_translation_limit (G 0) (hG 0).1
        (hG 0).2.2.1 (hG 0).2.2.2.1 H _ hh hg
  change ¬ ∀ x y : F.U 0,
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) at hng
  push Not at hng
  obtain ⟨x, y, hxy⟩ := hng
  refine ⟨x, y, ?_, (F.orbitDistanceLimit_pos_iff_not_contracting x y).mpr hxy,
    F.orbitDistance_tendsto_limit x y⟩
  intro he
  exact hxy (tendsto_const_nhds.congr' (he.eventually_distance_zero.mono (fun n hn => hn.symm)))

/-- The positive, nontrivially convergent mode required for bimodality.
Existence of a noncoalescing contracting pair is a separate obligation. -/
theorem exists_semicontracting_pair_of_thin_infinitesimallySemiContracting
    (F : HyperbolicSystem) (hthin : F.EssentiallyThin)
    (hF : F.InfinitesimallySemiContracting) :
    ∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hF z).1
  obtain ⟨x, y, hne, hp, ht⟩ := F.exists_positive_limit_pair_of_thin_noncontracting hthin hnc
  exact ⟨x, y, hne, F.orbitDistanceLimit x y, hp, ht,
    F.orbitDistanceLimit_lt_of_infinitesimallySemiContracting hF x y hne⟩

end MCWDClassification.HyperbolicSystem
