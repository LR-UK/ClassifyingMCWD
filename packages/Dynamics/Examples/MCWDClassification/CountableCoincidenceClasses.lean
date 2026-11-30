module
public import MCWDClassification.UncountableRegularLeaves
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.OrbitBehaviour
public import MCWDClassification.PreferredLiftBridges
public import BoundedWanderingDomains.Surfaces.FiniteFibers

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Each exceptional class consists of countably many points: lift to the
disc, use the discrete fibres of each open holomorphic iterate, then take
the countable union over times. This excludes the exceptional set E when
selecting witnesses on contracting leaves (original lines 192--194). -/
theorem HyperbolicSystem.countable_eventuallyCoincident_class
    (F : HyperbolicSystem) (x : F.U 0) :
    {y : F.U 0 | F.EventuallyCoincident x y}.Countable := by
  obtain ⟨P⟩ := nonempty_preferredDiscLift F x
  let T : ∀ n, unitDisc → F.U n := fun n a => F.orbit ((P.cover 0).projection a) n
  have hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (T n) := by
    intro n
    induction n with
    | zero => exact (P.cover 0).holomorphic
    | succ n ih => exact (F.holomorphic n).comp ih
  have hopen (n : ℕ) : IsOpenMap (T n) :=
    (P.orbit_isOpenMap n).comp (P.cover 0).covering.isOpenMap
  have hc (n : ℕ) : {a : unitDisc | T n a = F.orbit x n}.Countable := by
    have hd := SurfaceDynamics.isDiscrete_fiber_of_isOpenMap_of_mdifferentiable
      (hopen n) (hhol n) (F.orbit x n)
    let : DiscreteTopology {a : unitDisc | T n a = F.orbit x n} :=
      isDiscrete_iff_discreteTopology.mp hd
    let : Countable {a : unitDisc | T n a = F.orbit x n} :=
      TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    exact Set.to_countable _
  have hu : (⋃ n, {a : unitDisc | T n a = F.orbit x n}).Countable :=
    Set.countable_iUnion hc
  apply (hu.image (P.cover 0).projection).mono
  rintro y ⟨n, hn⟩
  obtain ⟨a, ha⟩ := (P.cover 0).surjective y
  refine ⟨a, mem_iUnion.mpr ⟨n, ?_⟩, ha⟩
  change F.orbit ((P.cover 0).projection a) n = F.orbit x n
  rw [ha]
  exact hn.symm

/-- An uncountable leaf (or any other uncountable set) contains a point
outside the exceptional class of a prescribed starting point. -/
theorem HyperbolicSystem.exists_noncoincident_mem_of_uncountable
    (F : HyperbolicSystem) (x : F.U 0) (S : Set (F.U 0))
    (hS : ¬ S.Countable) :
    ∃ y ∈ S, ¬ F.EventuallyCoincident x y := by
  by_contra h
  push Not at h
  exact hS ((F.countable_eventuallyCoincident_class x).mono h)

/-- On a regular descended coordinate leaf there is a point whose orbit
never coalesces with that of the base point. The local coordinate is the
one used in the foliation construction, not an assumption of noncoalescence. -/
theorem HyperbolicSystem.exists_noncoincident_on_regular_levelComponent
    (F : HyperbolicSystem) (e : OpenPartialHomeomorph ℂ (F.U 0))
    (q : ℂ → ℂ) (u : F.U 0 → ℝ) (z : ℂ) (hz : z ∈ e.source)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hrel : ∀ a ∈ e.source, u (e a) = (q a).im) :
    ∃ y ∈ levelComponent u (e z), ¬ F.EventuallyCoincident (e z) y :=
  F.exists_noncoincident_mem_of_uncountable (e z) _
    (descended_regular_levelComponent_not_countable e q u z hz hq hd hrel)

end MCWDClassification
