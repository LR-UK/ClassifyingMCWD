module
public import MCWDClassification.MinimisingLifts
public import MCWDClassification.ProperLevelLeaves
public import MCWDClassification.DiscStrictSchwarz

@[expose] public section
open Set Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A nonempty closed subset of the disc has a closest point in the
hyperbolic metric. The proof uses the existing compact distance sublevels. -/
theorem exists_minimising_disc_point (a : unitDisc) (S : Set unitDisc)
    (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ b ∈ S, ∀ c ∈ S,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) b ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) c := by
  obtain ⟨b₀, hb₀⟩ := hne
  let R := RiemannDynamics.hyperbolicDistDisk (a : ℂ) b₀
  let K := S ∩ {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) b ≤ R}
  have hc : IsCompact K := (disc_sublevel_isCompact a R).inter_left hS
  obtain ⟨b, hb, hmin⟩ := hc.exists_isMinOn ⟨b₀, hb₀, show RiemannDynamics.hyperbolicDistDisk (a : ℂ) b₀ ≤ R from le_rfl⟩
    (disc_distance_continuous a).continuousOn
  refine ⟨b, hb.1, fun c hcs => ?_⟩
  by_cases hcr : RiemannDynamics.hyperbolicDistDisk (a : ℂ) c ≤ R
  · exact hmin ⟨hcs, hcr⟩
  · exact hb.2.trans (le_of_not_ge hcr)

/-- The infimum defining distance to a nonempty closed disc subset is attained. -/
theorem exists_disc_distance_eq_sInf (a : unitDisc) (S : Set unitDisc)
    (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ b ∈ S, RiemannDynamics.hyperbolicDistDisk (a : ℂ) b =
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk (a : ℂ) c) '' S) := by
  obtain ⟨b, hb, hmin⟩ := exists_minimising_disc_point a S hS hne
  refine ⟨b, hb, le_antisymm ?_ ?_⟩
  · apply le_csInf (hne.image _)
    rintro r ⟨c, hc, rfl⟩
    exact hmin c hc
  · have hbdd : BddBelow ((fun c : unitDisc =>
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) c) '' S) :=
      ⟨0, by rintro r ⟨c, hc, rfl⟩; exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
    exact csInf_le hbdd ⟨b, hb, rfl⟩

/-- In particular, a connected leaf of a continuous real coordinate has
an attained hyperbolic distance from each point of the disc. -/
theorem exists_levelComponent_distance_minimum
    (u : unitDisc → ℝ) (hu : Continuous u) (a x : unitDisc) :
    ∃ b ∈ levelComponent u x, RiemannDynamics.hyperbolicDistDisk (a : ℂ) b =
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk (a : ℂ) c) ''
        levelComponent u x) :=
  exists_disc_distance_eq_sInf a _ (isClosed_levelComponent u hu x)
    ⟨x, mem_levelComponent u x⟩

/-- The strict pointed Schwarz inequality remains strict for distance to
a closed leaf avoiding zero: choose a source minimiser before applying it.
The target set need not itself have an attained infimum. -/
theorem strict_disc_set_distance_of_deriv_norm_lt_one
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg0 : g discZero = discZero)
    (hdlt : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ < 1)
    (S T : Set unitDisc) (hS : IsClosed S) (hne : S.Nonempty)
    (hzero : discZero ∉ S) (hm : MapsTo g S T) :
    sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' T) <
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' S) := by
  obtain ⟨b, hb, heq⟩ := exists_disc_distance_eq_sInf discZero S hS hne
  have hb0 : b ≠ discZero := fun h => hzero (h ▸ hb)
  have hlt := unitDisc_distance_lt_of_deriv_norm_lt_one hg hg0 hdlt b hb0
  have hle : sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' T) ≤
      RiemannDynamics.hyperbolicDistDisk 0 (g b : ℂ) := by
    have hbdd : BddBelow ((fun c : unitDisc =>
        RiemannDynamics.hyperbolicDistDisk 0 c) '' T) :=
      ⟨0, by rintro r ⟨c, hc, rfl⟩; exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
    exact csInf_le hbdd ⟨g b, hm hb, rfl⟩
  exact heq ▸ hle.trans_lt hlt

end MCWDClassification
