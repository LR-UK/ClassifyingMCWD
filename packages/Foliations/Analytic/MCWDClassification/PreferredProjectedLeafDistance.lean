module
public import MCWDClassification.ProjectedLeafDistance
public import MCWDClassification.PreferredLocalLeafIdentity

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Compact hyperbolic sublevels lie in a strictly smaller Euclidean disc. -/
theorem disc_sublevel_norm_bound (a b : unitDisc) :
    ∃ r : ℝ, r < 1 ∧ ∀ c : unitDisc,
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) c ≤
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) b → ‖(c : ℂ)‖ < r := by
  let K := {c : unitDisc | RiemannDynamics.hyperbolicDistDisk (a : ℂ) c ≤
    RiemannDynamics.hyperbolicDistDisk (a : ℂ) b}
  have hK : IsCompact K := disc_sublevel_isCompact a _
  obtain ⟨c, hc, hmax⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨b, show RiemannDynamics.hyperbolicDistDisk (a : ℂ) b ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) b from le_rfl⟩)
    continuous_subtype_val.norm.continuousOn
  have hc1 : ‖(c : ℂ)‖ < 1 := mem_ball_zero_iff.mp c.property
  refine ⟨(‖(c : ℂ)‖ + 1) / 2, by linarith, ?_⟩
  intro d hd
  have hdc : ‖(d : ℂ)‖ ≤ ‖(c : ℂ)‖ := hmax hd
  linarith

/-- The downstairs/upstairs contracting-leaf distance equality along a
preferred orbit. The local saturation needed for the distance comparison
is derived from limit-map equivariance and the translation action. -/
theorem PreferredDiscLift.eventually_projected_contracting_leaf_distance
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (htail : TendstoLocallyUniformly G id atTop)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (w : unitDisc) :
    ∀ᶠ n in atTop,
      let S := levelComponent (fun b : unitDisc => (D.coordinate (G n b)).im)
        (liftedDiscIterate P.map 0 n w)
      sInf ((fun y => coverDistance (P.cover n) ((P.cover n).projection discZero) y) ''
        ((P.cover n).projection '' S)) =
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' S) := by
  obtain ⟨r, hr, hbound⟩ := disc_sublevel_norm_bound discZero w
  filter_upwards [P.eventually_local_coordinate_leaf_identity D G hG htail hrec w hr] with n hn
  dsimp only
  apply projected_set_distance_eq_of_local_saturation (P.cover n) discZero _
    (liftedDiscIterate P.map 0 n w) (mem_levelComponent _ _)
  intro b hb hdist
  obtain ⟨c, hc, hcb⟩ := hb
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element (P.cover n) c b hcb
  obtain ⟨t, ht⟩ := D.action (Ψ n γ)
  have hcoord : (D.coordinate (G n b)).im = (D.coordinate (G n c)).im := by
    rw [← hγ, hequiv, ht]
    simp
  have hcval := levelComponent_subset
    (fun b : unitDisc => (D.coordinate (G n b)).im) (liftedDiscIterate P.map 0 n w) hc
  have hfixed : G n (liftedDiscIterate P.map 0 n w) = G 0 w := by
    simpa only [Nat.zero_add] using (P.limit_factor_through_iterate G hrec 0 n w).symm
  have hvalue : (D.coordinate (G n b)).im = (D.coordinate (G 0 w)).im := by
    exact hcoord.trans (by simpa only [Set.mem_ofPred_eq, hfixed] using hcval)
  have horbit := disc_distance_nonexpansive (P.pointed_lifted_iterate 0 n).1 discZero w
  rw [(P.pointed_lifted_iterate 0 n).2] at horbit
  have hbr : ‖(b : ℂ)‖ < r := hbound b (hdist.trans horbit)
  have hid := hn Complex.imLm
  have hm : b ∈ {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
      {b : unitDisc | (D.coordinate (G n b)).im = (D.coordinate (G 0 w)).im} := ⟨hbr, hvalue⟩
  change {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
      levelComponent (fun b : unitDisc => (D.coordinate (G n b)).im)
        (liftedDiscIterate P.map 0 n w) =
    {b : unitDisc | ‖(b : ℂ)‖ < r} ∩
      {b : unitDisc | (D.coordinate (G n b)).im = (D.coordinate (G 0 w)).im} at hid
  rw [← hid] at hm
  exact hm.2

end MCWDClassification
