module
public import MCWDClassification.AnnularProjectedLeafLoops
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- A continuous locally injective map on a compact space has finite
fibres. This records finiteness of repeated visits for the projected
joining paths in Theorem 4.7. -/
theorem finite_fibre_of_compact_locallyInjective
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T1Space Y]
    (f : X → Y) (hf : Continuous f) (hi : IsLocallyInjective f) (y : Y) :
    {x | f x = y}.Finite := by
  have hc : IsCompact {x | f x = y} := (isClosed_singleton.preimage hf).isCompact
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hinj⟩ := hi x
  refine ⟨U, hU, ?_⟩
  ext a
  constructor
  · rintro ⟨ha, hay⟩
    exact hinj ha hxU (hay.trans hx.symm)
  · intro ha
    have hax : a = x := ha
    subst a
    exact ⟨hxU, hx⟩

/-- The injective upstairs arc visits any given surface point only
finitely many times after projection by a universal disc cover. This does
not yet assert a constant covering degree or a simple closed image. -/
theorem projected_injective_arc_finite_fibres
    {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (β : C(Icc (0 : ℝ) 1, unitDisc))
    (hi : Injective β) (y : M) :
    {t : Icc (0 : ℝ) 1 | p.projection (β t) = y}.Finite :=
  finite_fibre_of_compact_locallyInjective (p.projection ∘ β)
    (p.holomorphic.continuous.comp β.continuous)
    (p.covering.isLocalHomeomorph.isLocallyInjective.comp_right β.continuous hi) y

end MCWDClassification
