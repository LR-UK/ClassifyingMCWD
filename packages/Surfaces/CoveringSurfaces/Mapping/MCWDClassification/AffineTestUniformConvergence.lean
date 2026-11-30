module
public import MCWDClassification.UniformPositiveAffineTestTrace
public import Mathlib.Topology.UniformSpace.UniformConvergence
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- The SAME affine parameterization converges uniformly under the
ordinary transverse shifts, not merely as an unparameterized carrier. -/
theorem affine_test_shift_tendsto_uniformly (z d n : ℂ) :
    TendstoUniformly (fun t s : ℝ => z+t • n+s • d) (fun s : ℝ => z+s • d) (𝓝 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hcont : Continuous (fun t : ℝ => |t| *‖n‖) := by fun_prop
  have ht : Tendsto (fun t : ℝ => |t| *‖n‖) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using hcont.tendsto 0
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with t ht
  intro s
  rw [dist_comm,affine_test_shift_distance]
  exact ht
end MCWDClassification
