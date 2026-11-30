module
public import MCWDClassification.LiftedContractionConverse
public import BoundedWanderingDomains.Surfaces.SimplyConnectedCoveringDiscs

@[expose] public section
open Set Filter Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- An injective disc covering preserves the distance between its chosen lifts. -/
theorem coverDistance_eq_of_injective {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (hp : Injective p.projection) (a b : unitDisc) :
    coverDistance p (p.projection a) (p.projection b) =
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) := by
  obtain ⟨c, hc, hd⟩ := exists_minimising_lift p a (p.projection b)
  exact hp hc ▸ hd

/-- The downstairs-to-lifted contraction implication when the covering maps
are eventually injective. The general deck-transformation case is separate. -/
theorem PreferredDiscLift.infinitesimallyContracting_of_global_eventually_injective
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hi : ∀ᶠ n in atTop, Injective (L.cover n).projection)
    (hF : F.GloballyContracting) : F.InfinitesimallyContracting := by
  apply L.infinitesimallyContracting_of_lifted_orbits_tendsto_zero
  intro x
  have hd := hF ((L.cover 0).projection x) ((L.cover 0).projection discZero)
  have he : (fun n => F.orbitDistance n ((L.cover 0).projection x)
      ((L.cover 0).projection discZero)) =ᶠ[atTop]
      (fun n => RiemannDynamics.hyperbolicDistDisk
        (liftedDiscIterate L.map 0 n x : ℂ) (discZero : ℂ)) := by
    filter_upwards [hi] with n hn
    unfold HyperbolicSystem.orbitDistance
    rw [coverDistance_independent (F.discCover n) (L.cover n),
      ← L.lifted_orbit_projects n x, ← L.lifted_orbit_projects n discZero,
      coverDistance_eq_of_injective (L.cover n) hn]
    congr 1
    exact congrArg Subtype.val (L.iterate_zero 0 n)
  have hd' := hd.congr' he
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : EMetricSpace unitDisc := MetricSpace.toEMetricSpace
  let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  exact tendsto_iff_dist_tendsto_zero.mpr hd'

/-- Corollary 4.2's reverse implication for systems whose surfaces are
simply connected at all sufficiently late times. -/
theorem PreferredDiscLift.infinitesimallyContracting_of_global_simplyConnected
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hsc : ∀ᶠ n in atTop, SimplyConnectedSpace (F.U n))
    (hF : F.GloballyContracting) : F.InfinitesimallyContracting := by
  apply L.infinitesimallyContracting_of_global_eventually_injective _ hF
  filter_upwards [hsc] with n hn
  let := hn
  exact (L.cover n).injective_of_simplyConnected

end MCWDClassification

