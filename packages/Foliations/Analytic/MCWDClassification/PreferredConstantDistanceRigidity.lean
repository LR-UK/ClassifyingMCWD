module
public import MCWDClassification.PreferredLeafDistanceChain
public import MCWDClassification.PreferredLimitLeafDistance
public import MCWDClassification.PreferredCoordinateLeafRigidity

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The eventual-constancy step of the revised foliation proof: a positive
constant orbit distance forces equality in the leaf-distance chain, hence
infinitesimal eventual isometry by pointed Schwarz--Pick rigidity. -/
theorem PreferredDiscLift.eventual_isometry_of_positive_constant_distance
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hzero : ∀ n, G n discZero = discZero)
    (htail : TendstoLocallyUniformly G id atTop)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (w : unitDisc)
    (hconstant : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      F.orbitDistance n ((P.cover 0).projection discZero) ((P.cover 0).projection w) = c) :
    F.InfinitesimallyEventuallyIsometric := by
  obtain ⟨c, hc, hconst⟩ := hconstant
  let T := levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w)
  let l := sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' T)
  have hl : l = c := by
    have hd := F.orbitDistance_tendsto_limit
      ((P.cover 0).projection discZero) ((P.cover 0).projection w)
    rw [P.distanceLimit_eq_limit_leaf_distance (G 0) (hlim 0) (hzero 0) D hgroups w] at hd
    exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (hconst.mono fun n hn => hn.symm))
  have havoid : discZero ∉ T := by
    intro hm
    have hb : BddBelow ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' T) :=
      ⟨0, by rintro r ⟨b, hb, rfl⟩; exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
    have hle : l ≤ RiemannDynamics.hyperbolicDistDisk 0 (discZero : ℂ) :=
      csInf_le hb ⟨discZero, hm, rfl⟩
    have hle0 : l ≤ 0 := by simpa only [discZero, RiemannDynamics.hyperbolicDistDisk_self] using hle
    exact (not_le_of_gt hc) (hl ▸ hle0)
  have heq (n : ℕ) : coverDistance (P.cover n) ((P.cover n).projection discZero)
      ((P.cover n).projection (liftedDiscIterate P.map 0 n w)) =
      F.orbitDistance n ((P.cover 0).projection discZero) ((P.cover 0).projection w) := by
    have hz := P.lifted_orbit_projects n discZero
    rw [P.iterate_zero] at hz
    rw [hz, P.lifted_orbit_projects]
    exact (coverDistance_independent (F.discCover n) (P.cover n) _ _).symm
  obtain ⟨k, hk, hkc⟩ := ((P.eventually_contracting_leaf_distance_chain
    D G hG hzero htail hrec Ψ hequiv w).and hconst).exists
  dsimp only at hk
  rw [heq, hkc] at hk
  apply P.eventual_isometry_of_contracting_leaf_distance_eq D G hG hzero hlim hrec w k havoid
  apply le_antisymm hk.2.2
  have hup := hk.2.1 ▸ hk.1
  exact hup.trans_eq hl.symm

end MCWDClassification
