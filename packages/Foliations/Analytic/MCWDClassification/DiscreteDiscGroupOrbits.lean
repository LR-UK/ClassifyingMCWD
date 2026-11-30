module
public import MCWDClassification.DiscMetric
public import MCWDClassification.CompactIntersectionStabilisation
public import MCWDClassification.DiscNonconstantComposition
public import BoundedWanderingDomains.Surfaces.FiniteFibers

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A closed discrete disc group has discrete orbits, using finiteness of
its elements whose translates meet a compact set. -/
theorem discrete_discSubgroup_orbit (H : ClosedSubgroup DiscAut)
    [DiscreteTopology H] (b : unitDisc) :
    IsDiscrete {a : unitDisc | ∃ γ : H, γ.val.val b = a} := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro a ha
  let K : Set unitDisc := {x | dist a x ≤ 1} ∪ {b}
  have hK : IsCompact K := (disc_sublevel_isCompact a 1).union isCompact_singleton
  have hfin := (finite_discGroup_compact_intersections H K hK).image
    (fun e : H => e.val.val b)
  have hf : ({x : unitDisc | ∃ e : H, e.val.val b = x} ∩ closedBall a 1).Finite := by
    apply hfin.subset
    rintro x ⟨⟨e, rfl⟩, hx⟩
    refine ⟨e, ⟨b, Or.inr rfl, Or.inl ?_⟩, rfl⟩
    change dist a (e.val.val b) ≤ 1
    simpa only [mem_closedBall, dist_comm] using hx
  have hamem : a ∈ {x : unitDisc | ∃ e : H, e.val.val b = x} ∩ closedBall a 1 :=
    ⟨ha, mem_closedBall_self (by norm_num)⟩
  obtain ⟨V, hV, heq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hf.isDiscrete a hamem
  refine ⟨V ∩ ball a 1, hV.inter isOpen_ball, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxV, hxB⟩, hxO⟩
    have hx : x ∈ V ∩ ({y : unitDisc | ∃ e : H, e.val.val b = y} ∩ closedBall a 1) :=
      ⟨hxV, hxO, ball_subset_closedBall hxB⟩
    rwa [heq] at hx
  · intro hx
    have hxa : x = a := hx
    subst x
    have hva : a ∈ V := by
      have h : a ∈ V ∩ ({y : unitDisc | ∃ e : H, e.val.val b = y} ∩ closedBall a 1) := by
        rw [heq]
        exact mem_singleton a
      exact h.1
    exact ⟨⟨hva, mem_ball_self (by norm_num)⟩, ha⟩

/-- The analytic preimage step in Proposition 4.8, reusing BoundedOrbit's
discrete-fibre theorem for nonconstant holomorphic surface maps. -/
theorem disc_nonconstant_preimage_discrete (G : unitDisc → unitDisc)
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c)
    (S : Set unitDisc) (hS : IsDiscrete S) : IsDiscrete (G ⁻¹' S) := by
  exact hS.preimage' hG.continuous.continuousOn
    (fun y => SurfaceDynamics.isDiscrete_fiber_of_isOpenMap_of_mdifferentiable
      (disc_nonconstant_isOpenMap G hG hn) hG y)

end MCWDClassification


