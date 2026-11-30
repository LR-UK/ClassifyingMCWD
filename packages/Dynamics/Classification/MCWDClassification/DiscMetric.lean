module
public import MCWDClassification.CoverLocalIsometry

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The disc hyperbolic distance induces the usual disc topology. -/
theorem discDistance_topology (U : Set unitDisc) :
    IsOpen U ↔ ∀ a ∈ U, ∃ r > 0, ∀ b : unitDisc,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) < r → b ∈ U := by
  constructor
  · intro ho a ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho a ha
    refine ⟨2 * Real.arsinh ε, mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hε), ?_⟩
    intro b hb
    have hbound := two_arsinh_norm_sub_le_disc_distance a.property b.property
    have hn : ‖(a : ℂ) - (b : ℂ)‖ < ε := by
      apply Real.arsinh_lt_arsinh.mp
      linarith
    exact hball (by simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn)
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨r, hr, hball⟩ := h a ha
    apply Filter.mem_of_superset ((isOpen_lt (disc_distance_continuous a) continuous_const).mem_nhds ?_) hball
    simpa only [Set.mem_ofPred_eq, RiemannDynamics.hyperbolicDistDisk_self] using hr

/-- Hyperbolic disc metric with its original topology, used only as a local instance. -/
@[instance_reducible] def discMetricSpace : MetricSpace unitDisc :=
  MetricSpace.ofDistTopology
    (fun a b => RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ))
    (fun a => RiemannDynamics.hyperbolicDistDisk_self a)
    (fun a b => RiemannDynamics.hyperbolicDistDisk_comm a b)
    (fun a b c => RiemannDynamics.hyperbolicDistDisk_triangle a.property b.property c.property)
    discDistance_topology
    (fun a b h => Subtype.ext ((RiemannDynamics.hyperbolicDistDisk_eq_zero_iff a.property b.property).mp h))

@[simp] theorem discMetricSpace_dist (a b : unitDisc) :
    discMetricSpace.dist a b = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) := rfl

end MCWDClassification
