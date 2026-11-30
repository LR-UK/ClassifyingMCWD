module
public import MCWDClassification.CoverDistanceSeparation
public import MCWDClassification.MinimisingLifts

@[expose] public section
open Set Function Metric
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A surface ball is the projection of a disc ball about any fixed lift. -/
theorem coverBall_eq_image (p : DiscCover M) (a : unitDisc) (r : ℝ) :
    {y | coverDistance p (p.projection a) y < r} =
      p.projection '' {b : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) < r} := by
  ext y
  constructor
  · intro hy
    obtain ⟨b, hb, hd⟩ := exists_minimising_lift p a y
    exact ⟨b, by simpa only [Set.mem_ofPred_eq, hd] using hy, hb⟩
  · rintro ⟨b, hb, rfl⟩
    exact (coverDistance_le p a b).trans_lt hb

/-- Balls for the covering distance are open in the given surface topology. -/
theorem coverBall_isOpen (p : DiscCover M) (x : M) (r : ℝ) :
    IsOpen {y | coverDistance p x y < r} := by
  obtain ⟨a, rfl⟩ := p.surjective x
  rw [coverBall_eq_image]
  exact p.covering.isOpenMap _ (isOpen_lt (disc_distance_continuous a) continuous_const)

/-- The quotient distance induces exactly the original surface topology. -/
theorem coverDistance_topology (p : DiscCover M) (U : Set M) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, coverDistance p x y < r → y ∈ U := by
  constructor
  · intro hU x hx
    obtain ⟨a, rfl⟩ := p.surjective x
    have hpre : IsOpen (p.projection ⁻¹' U) := hU.preimage p.holomorphic.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre a hx
    refine ⟨2 * Real.arsinh ε, mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hε), ?_⟩
    intro y hy
    obtain ⟨b, hb, hd⟩ := exists_minimising_lift p a y
    have hbound := two_arsinh_norm_sub_le_disc_distance a.property b.property
    have hn : ‖(a : ℂ) - (b : ℂ)‖ < ε := by
      apply Real.arsinh_lt_arsinh.mp
      rw [hd] at hy
      linarith
    have hbball : b ∈ Metric.ball a ε := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hn
    have hu := hball hbball
    simpa only [Set.mem_preimage, hb] using hu
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r, hr, hball⟩ := h x hx
    apply Filter.mem_of_superset ((coverBall_isOpen p x r).mem_nhds ?_) hball
    simpa only [Set.mem_ofPred_eq, coverDistance_self] using hr

/-- The actual metric structure obtained from the covering distance.
Its topology agrees definitionally with the pre-existing surface topology;
this is not registered as a competing global instance. -/
@[instance_reducible] def coverMetricSpace (p : DiscCover M) : MetricSpace M :=
  MetricSpace.ofDistTopology (coverDistance p) (coverDistance_self p)
    (coverDistance_comm p) (coverDistance_triangle p) (coverDistance_topology p)
    (fun x y h => (coverDistance_eq_zero_iff p x y).mp h)

@[simp] theorem coverMetricSpace_dist (p : DiscCover M) (x y : M) :
    (coverMetricSpace p).dist x y = coverDistance p x y := rfl

theorem coverMetricSpace_topology (p : DiscCover M) :
    (coverMetricSpace p).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := rfl

end MCWDClassification

