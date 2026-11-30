module
public import MCWDClassification.Prop52ParabolicBoundaryConvergence
public import MCWDClassification.BoundaryCayleyCoordinates
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The existing boundary Cayley formula is jointly continuous in its
boundary parameter and interior argument. -/
theorem prop52_boundaryCayley_jointly_continuous :
    Continuous (fun p : Circle × unitDisc => boundaryCayley p.1 (p.2 : ℂ)) := by
  have ha : Continuous (fun p : Circle × unitDisc => ((p.1 : ℂ)⁻¹)) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ (fun p => by
      have hn := Circle.norm_coe p.1
      apply norm_ne_zero_iff.mp
      change ‖(p.1 : ℂ)‖ ≠ 0
      rw [hn]
      exact one_ne_zero)
  have hz : Continuous (fun p : Circle × unitDisc => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hrot := ha.mul hz
  unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane
  exact (continuous_const.mul (continuous_const.add hrot)).div
    (continuous_const.sub hrot) (fun p =>
      RiemannDynamics.one_sub_ne_zero_of_mem_ball (by
        simpa only [mem_ball_zero_iff, norm_mul, norm_inv,
          Circle.norm_coe, inv_one, one_mul] using (mem_ball_zero_iff.mp p.2.property)))

/-- Converging boundary poles yield locally uniform convergence of the
full normalised half-plane coordinates. This is a direct continuity proof
for the established formula, with no assumed coordinate convergence. -/
theorem prop52_normalized_cayley_coordinates_tendsto
    {ι : Type*} {l : Filter ι} {a : ι → Circle} {b : Circle}
    (ha : Tendsto a l (𝓝 b)) :
    TendstoLocallyUniformly
      (fun i (z : unitDisc) => boundaryCayley (a i) z - Complex.I)
      (fun z : unitDisc => boundaryCayley b z - Complex.I) l := by
  let C (q : Circle) : C(unitDisc, ℂ) := ⟨fun z => boundaryCayley q z - Complex.I,
    ((prop52_boundaryCayley_jointly_continuous.comp
      (continuous_const.prodMk continuous_id)).sub continuous_const)⟩
  have hC : Continuous C := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact prop52_boundaryCayley_jointly_continuous.sub continuous_const
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (hC.continuousAt.tendsto.comp ha)

namespace PreferredDiscLift.AnnularCoordinateData

/-- The Cayley auxiliary coordinates selected from the ACTUAL small deck
endpoints converge in the parabolic retained-limit branch. Finite-stage
hyperbolic generators still require the separate logarithmic strip-to-
half-plane comparison; this theorem does not identify these auxiliary
Cayley maps with their full translation coordinates. -/
theorem prop52_actual_parabolic_auxiliary_cayley_convergence
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : ClosedDisc)
    (hp : discBoundaryFixedPoints σ.val = {p})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a : ℕ → ClosedDisc) (ha : ∀ n, a n ∈ discBoundaryFixedPoints (γ n).val) :
    ∃ (q : ℕ → Circle) (r : Circle),
      (∀ n, (q n : ℂ) = (a n : ℂ)) ∧ (r : ℂ) = (p : ℂ) ∧
      TendstoLocallyUniformly
        (fun n (v : unitDisc) => boundaryCayley (q n) v - Complex.I)
        (fun v : unitDisc => boundaryCayley r v - Complex.I) atTop := by
  have hpf : p ∈ discBoundaryFixedPoints σ.val := by rw [hp]; exact mem_singleton p
  let q (n : ℕ) : Circle := ⟨(a n : ℂ), mem_sphere_zero_iff_norm.mpr (ha n).1⟩
  let r : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hpf.1⟩
  have hq : Tendsto q atTop (𝓝 r) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (p : ℂ))
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (A.prop52_actual_parabolic_boundary_endpoints_tendsto hgeom σ hσ p hp γ hne hγ a ha)
  exact ⟨q, r, fun _ => rfl, rfl, prop52_normalized_cayley_coordinates_tendsto hq⟩

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
