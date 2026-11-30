module
public import NoWanderingDomains.Sphere.SphericalMetric
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology OnePoint ENNReal
namespace MCWDClassification

/-- Reuse the existing exact spherical-topology identification to expose
continuity of the SAME unit-sphere stereographic embedding. -/
theorem continuous_unitSphere_stereoEmbed : Continuous NoWanderingDomains.stereoEmbed := by
  rw [continuous_def]
  intro O hO
  apply (NoWanderingDomains.sphericalDist_induces_topology _).mpr
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO (NoWanderingDomains.stereoEmbed z) hz
  refine ⟨ε,hε,fun w hw => hball ?_⟩
  change dist (NoWanderingDomains.stereoEmbed w) (NoWanderingDomains.stereoEmbed z) < ε
  rw [dist_comm,NoWanderingDomains.dist_stereoEmbed_eq_sphericalDist]
  exact hw

/-- The actual existing stereographic embedding is a closed embedding;
compactness is that of the genuine OnePoint sphere. -/
theorem isClosedEmbedding_unitSphere_stereoEmbed :
    Topology.IsClosedEmbedding NoWanderingDomains.stereoEmbed := by
  apply continuous_unitSphere_stereoEmbed.isClosedEmbedding
  intro z w hzw
  apply (NoWanderingDomains.sphericalDist_eq_zero_iff z w).mp
  rw [←NoWanderingDomains.dist_stereoEmbed_eq_sphericalDist,hzw,dist_self]

/-- A compact subset of an actual plane target has uniform positive
unit-sphere chordal separation from its spherical frontier, including
infinity. The separating constant is DERIVED by compact metric separation. -/
theorem compact_target_spherical_frontier_separation
    {V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ η : NNReal, 0 < η ∧ ∀ x ∈ K,
      ∀ y ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' V),
        (η : ENNReal) < edist (NoWanderingDomains.stereoEmbed (x : OnePoint ℂ))
          (NoWanderingDomains.stereoEmbed y) := by
  let A : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' K
  let B : Set (OnePoint ℂ) := frontier (((↑) : ℂ → OnePoint ℂ) '' V)
  have hAc : IsCompact A := hK.image OnePoint.continuous_coe
  have hBc : IsCompact B := isClosed_frontier.isCompact
  have hAB : Disjoint A B := disjoint_left.mpr (by
    rintro z ⟨x,hx,rfl⟩ hz
    exact hz.2 (by
      rw [(OnePoint.isOpen_image_coe.mpr hV).interior_eq]
      exact mem_image_of_mem _ (hKV hx)))
  have hdis : Disjoint (NoWanderingDomains.stereoEmbed '' A) (NoWanderingDomains.stereoEmbed '' B) := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have hyx' := isClosedEmbedding_unitSphere_stereoEmbed.injective hyx
    exact disjoint_left.mp hAB hx (hyx' ▸ hy)
  obtain ⟨η,hη,hsep⟩ := Metric.exists_pos_forall_lt_edist
    (hAc.image continuous_unitSphere_stereoEmbed)
    (hBc.image continuous_unitSphere_stereoEmbed).isClosed hdis
  exact ⟨η,hη,fun x hx y hy => hsep _ (mem_image_of_mem _ (mem_image_of_mem _ hx))
    _ (mem_image_of_mem _ hy)⟩

end MCWDClassification
