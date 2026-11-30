module
public import MCWDClassification.Dynamics
public import MCWDClassification.Sections.Section02Schwarz

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The Schwarz--Pick equality case at an orbit point detects a covering
of the whole surface, not just the image of the orbit. -/
theorem distortion_eq_one_iff_covering (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) :
    F.distortion n z = 1 ↔ IsCoveringMap (F.map n) ∧ Surjective (F.map n) :=
  (theorem_2_3 (F.discCover n) (F.discCover (n + 1))
    (F.holomorphic n) (F.orbit z n)).2

/-- The covering-map step at source line 798 of Corollary 4.4.
This does not assert double connectivity or finite covering degree. -/
theorem infinitesimallyEventuallyIsometric_iff_eventually_covering (F : HyperbolicSystem) :
    F.InfinitesimallyEventuallyIsometric ↔
      ∃ N : ℕ, ∀ n ≥ N, IsCoveringMap (F.map n) ∧ Surjective (F.map n) := by
  constructor
  · rintro ⟨N, hN⟩
    let z : F.U 0 := Classical.choice inferInstance
    exact ⟨N, fun n hn => (F.distortion_eq_one_iff_covering n z).mp (hN n hn z)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn z => (F.distortion_eq_one_iff_covering n z).mpr (hN n hn)⟩

/-- The same conclusion in the eventual notation used for systems. -/
theorem eventually_covering_of_infinitesimallyEventuallyIsometric (F : HyperbolicSystem)
    (hF : F.InfinitesimallyEventuallyIsometric) :
    ∀ᶠ n : ℕ in atTop, IsCoveringMap (F.map n) ∧ Surjective (F.map n) := by
  obtain ⟨N, hN⟩ := F.infinitesimallyEventuallyIsometric_iff_eventually_covering.mp hF
  exact eventually_atTop.2 ⟨N, hN⟩

end MCWDClassification.HyperbolicSystem
