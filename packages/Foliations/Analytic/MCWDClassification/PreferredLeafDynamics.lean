module
public import MCWDClassification.DiscCoordinateLeafDynamics
public import MCWDClassification.GrandOrbits

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Iterate the recurrence for the limit maps, with the paper's time indices. -/
theorem limit_map_lifted_iterate_identity
    (g G : ℕ → unitDisc → unitDisc)
    (hrec : ∀ k a, G k a = G (k + 1) (g k a)) (k n : ℕ) (a : unitDisc) :
    G (k + n) (liftedDiscIterate g k n a) = G k a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [liftedDiscIterate, Function.comp_apply, Nat.add_succ] using
      (hrec (k + n) (liftedDiscIterate g k n a)).symm.trans ih

/-- The connected-leaf implication in original TEX line 888, now for the
preferred lifted orbits and their projected surface foliations. -/
theorem PreferredDiscLift.eventually_same_leaf_of_equal_limit_coordinate
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (htail : TendstoLocallyUniformly G id atTop)
    (hiter : TendstoLocallyUniformly (fun n => liftedDiscIterate P.map 0 n) (G 0) atTop)
    (hrec : ∀ k a, G k a = G (k + 1) (P.map k a))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a)
    (hr : ∀ a ∈ Ω, φ (ψ a) = a)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b : unitDisc => ℓ (φ (G n b))) a)
    (a b : unitDisc) (heq : ℓ (φ (G 0 a)) = ℓ (φ (G 0 b))) :
    ∀ᶠ n in atTop, F.orbit ((P.cover 0).projection b) n ∈
      (C n).leaf (F.orbit ((P.cover 0).projection a) n) := by
  have hid (w : unitDisc) (n : ℕ) :
      G n (liftedDiscIterate P.map 0 n w) = G 0 w := by
    simpa only [Nat.zero_add] using limit_map_lifted_iterate_identity P.map G hrec 0 n w
  have hconv (w : unitDisc) :=
    (tendstoLocallyUniformlyOn_univ.mpr hiter).tendsto_at (mem_univ w)
  have hd := disc_limit_equal_coordinate_eventually_same_leaf G hG htail
    Ω hΩ φ ψ hψ hmψ hl hr ℓ
    (fun n => liftedDiscIterate P.map 0 n a) (fun n => liftedDiscIterate P.map 0 n b)
    (G 0 a) (G 0 b) (hmφ (G 0 a).property) (hmφ (G 0 b).property)
    (hconv a) (hconv b) (Eventually.of_forall (hid a)) (Eventually.of_forall (hid b)) heq
  have hp := eventually_same_projected_leaf_of_disc_leaves F P.cover C
    (fun n b => ℓ (φ (G n b))) hleaf
    (fun n => liftedDiscIterate P.map 0 n a) (fun n => liftedDiscIterate P.map 0 n b) hd
  simpa only [P.lifted_orbit_projects] using hp

/-- Membership in one projected leaf gives equality of the initial limit
coordinates whenever the coordinate is invariant under deck transformations.
This converse does not need a near-identity hypothesis. -/
theorem PreferredDiscLift.limit_coordinate_eq_of_same_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hrec : ∀ k a, G k a = G (k + 1) (P.map k a))
    (u : unitDisc → ℝ)
    (hdeck : ∀ n (γ : discDeckGroup (P.cover n)) a,
      u (G n (γ.val.val a)) = u (G n a))
    (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => u (G n b)) a)
    (a b : unitDisc) (n : ℕ)
    (h : F.orbit ((P.cover 0).projection b) n ∈
      (C n).leaf (F.orbit ((P.cover 0).projection a) n)) :
    u (G 0 a) = u (G 0 b) := by
  rw [← P.lifted_orbit_projects n a, ← P.lifted_orbit_projects n b, hleaf] at h
  obtain ⟨w, hw, hpw⟩ := h
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element (P.cover n)
    (liftedDiscIterate P.map 0 n b) w hpw.symm
  have hv := levelComponent_subset (fun v => u (G n v))
    (liftedDiscIterate P.map 0 n a) hw
  change u (G n w) = u (G n (liftedDiscIterate P.map 0 n a)) at hv
  rw [← hγ, hdeck] at hv
  have hi (v : unitDisc) : G n (liftedDiscIterate P.map 0 n v) = G 0 v := by
    simpa only [Nat.zero_add] using limit_map_lifted_iterate_identity P.map G hrec 0 n v
  simpa only [hi] using hv.symm

end MCWDClassification
