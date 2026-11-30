module
public import MCWDClassification.GrandOrbitCompactCancellation
public import MCWDClassification.PreferredFiniteTailConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Preferred maps are eventually injective on each fixed compact subset
of the disc in the noncontracting case, as used in Lemma 4.3. -/
theorem eventually_map_injOn_compact
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (K : Set unitDisc) (hK : IsCompact K) :
    ∀ᶠ k in atTop, InjOn (L.map k) K := by
  obtain ⟨r, hr, hb⟩ := compact_disc_norm_bound K hK
  have ht : TendstoLocallyUniformlyOn
      (fun k => planeExtension (fun u => (L.map k u : ℂ))) id atTop (ball (0 : ℂ) 1) := by
    simpa only [liftedDiscIterate, Nat.add_zero, Function.comp_id, id_eq] using
      L.selected_iterate_maps_tendsto_id hs id (fun _ => 1) tendsto_id
  have hi := eventually_injOn_closedDisc_of_locallyUniform_id _
    (fun k => planeExtension_differentiableOn
      ((mdifferentiable_subtype_val unitDisc).comp (L.holomorphic k))) ht hr
  filter_upwards [hi] with k hk
  intro x hx y hy he
  apply Subtype.ext
  apply hk (mem_closedBall_zero_iff.2 (hb x hx)) (mem_closedBall_zero_iff.2 (hb y hy))
  simpa only [planeExtension_coe, Function.comp_apply] using congrArg Subtype.val he

/-- Hyperbolic closed discs are compact, so the preceding injectivity
statement applies to the disc used in the radius argument. -/
theorem eventually_map_injOn_hyperbolic_disc
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (R : ℝ) :
    ∀ᶠ k in atTop, InjOn (L.map k)
      {u : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (u : ℂ) ≤ R} := by
  exact L.eventually_map_injOn_compact hs _ (disc_sublevel_isCompact discZero R)

end MCWDClassification.PreferredDiscLift
