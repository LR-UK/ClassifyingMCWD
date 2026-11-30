module
public import MCWDClassification.GeometricDiscOrbits
public import MCWDClassification.TranslationOrbitDistanceLimits

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- The geometric covering-fibre convergence used in Theorem 4.6 follows
from geometric deck-group convergence and convergence of a chosen lift.
The identification of fibres with deck orbits uses genuine deck transitivity. -/
theorem geometric_cover_fibres_of_deck_groups
    (F : HyperbolicSystem) (w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (y : ℕ → unitDisc) (b : unitDisc)
    (hproj : ∀ n, (p n).projection (y n) = F.orbit w n)
    (hy : Tendsto y atTop (𝓝 b)) (H : ClosedSubgroup DiscAut)
    (hgroups : GeometricallyConverges (fun n => (discDeckGroup (p n) : Set DiscAut)) H) :
    GeometricallyConverges (fun n => {v | (p n).projection v = F.orbit w n})
      {v | ∃ γ : H, γ.val.val b = v} := by
  have hS (n : ℕ) : {v : unitDisc | ∃ g ∈ (discDeckGroup (p n) : Set DiscAut),
      g.val (y n) = v} = {v | (p n).projection v = F.orbit w n} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hg (y n)).trans (hproj n)
    · intro hv
      obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element (p n) (y n) v ((hproj n).trans hv.symm)
      exact ⟨γ.val, γ.property, hγ⟩
  have hB : {v : unitDisc | ∃ g ∈ (H : Set DiscAut), g.val b = v} =
      {v | ∃ γ : H, γ.val.val b = v} := by
    ext v
    constructor
    · rintro ⟨g, hg, hgv⟩
      exact ⟨⟨g, hg⟩, hgv⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨γ.val, γ.property, hγ⟩
  have ht := hgroups.disc_orbits _ _ y b hy
  simpa only [hS, hB] using ht

/-- Contraction is equivalent to a shared limit-group orbit, now with
covering-fibre convergence derived from the preceding group and lift limits.
The eventual connected-leaf statement remains separate. -/
theorem orbitDistance_tendsto_zero_iff_same_orbit_of_deck_limits
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x y : ℕ → unitDisc) (a b : unitDisc)
    (hpx : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hpy : ∀ n, (p n).projection (y n) = F.orbit w n)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgroups : GeometricallyConverges (fun n => (discDeckGroup (p n) : Set DiscAut)) H) :
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ↔
      ∃ γ : H, γ.val.val b = a := by
  exact orbitDistance_tendsto_zero_iff_same_translation_orbit F z w p x a b hpx hx H Ω hconj
    (geometric_cover_fibres_of_deck_groups F w p y b hpy hy H hgroups)

/-- Distinct limit-group orbits give a strictly positive distance limit.
Eventual constancy versus strict decrease is not asserted by this lemma. -/
theorem orbitDistance_positive_limit_of_distinct_deck_limit_orbits
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x y : ℕ → unitDisc) (a b : unitDisc)
    (hpx : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hpy : ∀ n, (p n).projection (y n) = F.orbit w n)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (hgroups : GeometricallyConverges (fun n => (discDeckGroup (p n) : Set DiscAut)) H)
    (hnot : ¬ ∃ γ : H, γ.val.val b = a) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let T : Set unitDisc := {v | ∃ γ : H, γ.val.val b = v}
  have hne : T.Nonempty := ⟨b, 1, rfl⟩
  have hclosed : IsClosed T := translation_model_orbit_isClosed H Ω hconj b
  refine ⟨discInfDist a T, (hclosed.notMem_iff_infDist_pos hne).mp hnot, ?_⟩
  exact tendsto_orbitDistance_of_geometric_fibres F z w p x a hpx hx T hne
    (geometric_cover_fibres_of_deck_groups F w p y b hpy hy H hgroups)

end MCWDClassification
