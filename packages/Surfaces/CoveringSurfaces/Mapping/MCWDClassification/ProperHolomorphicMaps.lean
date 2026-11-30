module
public import MCWDClassification.CoveringFibreCardinality
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.PreferredLiftBridges
public import BoundedWanderingDomains.Surfaces.FiniteFibers
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Properness makes every fibre compact; the existing open holomorphic
surface theorem makes it discrete, hence finite. -/
theorem finite_fibre_of_proper_open_holomorphic
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
    {f : X → Y} (hp : IsProperMap f) (ho : IsOpenMap f)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  exact (hp.isCompact_preimage isCompact_singleton).finite
    (SurfaceDynamics.isDiscrete_fiber_of_isOpenMap_of_mdifferentiable ho hh y)

/-- A nonempty proper open image in a connected target is the whole target. -/
theorem surjective_of_proper_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [PreconnectedSpace Y] {f : X → Y}
    (hp : IsProperMap f) (ho : IsOpenMap f) : Surjective f := by
  exact range_eq_univ.mp
    (IsClopen.eq_univ ⟨hp.isClosed_range, ho.isOpen_range⟩ (range_nonempty f))

/-- The no-ramification part of the finite proper branch is a covering,
using Mathlib's closed-map/finite-fibre covering theorem. -/
theorem covering_of_proper_open_holomorphic_localHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    [T2Space X] [T2Space Y] {f : X → Y}
    (hp : IsProperMap f) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hl : IsLocalHomeomorph f) : IsCoveringMap f := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    exact finite_fibre_of_proper_open_holomorphic hp hl.isOpenMap hh y
  · simpa only [preimage_univ] using hl.isLocalHomeomorphOn

/-- In the unramified finite proper branch the common number of sheets
is a positive integer, with no normal-cover hypothesis. -/
theorem finite_degree_of_proper_holomorphic_localHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    [T2Space X] [T2Space Y] [Nonempty X] [PreconnectedSpace Y]
    {f : X → Y} (hp : IsProperMap f)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hl : IsLocalHomeomorph f) :
    ∃ d : ℕ, 0 < d ∧ ∀ y, ENat.card (f ⁻¹' {y}) = (d : ℕ∞) :=
  exists_finite_covering_degree
    (covering_of_proper_open_holomorphic_localHomeomorph hp hh hl)
    (finite_fibre_of_proper_open_holomorphic hp hl.isOpenMap hh)

namespace HyperbolicSystem

/-- Apply the generic finite-fibre theorem to the actual system maps. -/
theorem map_fibre_finite_of_proper (F : HyperbolicSystem) (n : ℕ)
    (hp : IsProperMap (F.map n)) (y : F.U (n + 1)) :
    (F.map n ⁻¹' {y}).Finite := by
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  exact finite_fibre_of_proper_open_holomorphic hp (P.system_map_isOpenMap n) (F.holomorphic n) y

theorem map_surjective_of_proper (F : HyperbolicSystem) (n : ℕ)
    (hp : IsProperMap (F.map n)) : Surjective (F.map n) := by
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  exact surjective_of_proper_open hp (P.system_map_isOpenMap n)

end HyperbolicSystem
end MCWDClassification
