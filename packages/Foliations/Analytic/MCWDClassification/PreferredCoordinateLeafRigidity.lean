module
public import MCWDClassification.PreferredLeafDistanceRigidity
public import MCWDClassification.PreferredLocalLeafIdentity

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Equality of the actual contracting-leaf distances forces eventual
isometry when the limiting leaf avoids the origin. Closedness and the
leaf-image inclusion are derived from the chosen holomorphic coordinate. -/
theorem PreferredDiscLift.eventual_isometry_of_contracting_leaf_distance_eq
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hzero : ∀ n, G n discZero = discZero)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (w : unitDisc) (k : ℕ)
    (havoid : discZero ∉ levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w))
    (heq : sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) ''
        levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w)) =
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) ''
        levelComponent (fun b : unitDisc => (D.coordinate (G k b)).im)
          (liftedDiscIterate P.map 0 k w))) :
    F.InfinitesimallyEventuallyIsometric := by
  have hc : Continuous (fun b : unitDisc => (D.coordinate b).im) :=
    Complex.continuous_im.comp (D.analytic.continuousOn.comp_continuous
      continuous_subtype_val (fun b => b.property))
  have hfixed : G k (liftedDiscIterate P.map 0 k w) = G 0 w := by
    simpa only [Nat.zero_add] using (P.limit_factor_through_iterate G hrec 0 k w).symm
  have hm : MapsTo (G k)
      (levelComponent (fun b : unitDisc => (D.coordinate (G k b)).im)
        (liftedDiscIterate P.map 0 k w))
      (levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w)) := by
    have h := mapsTo_levelComponent (fun b : unitDisc => (D.coordinate (G k b)).im)
      (fun b : unitDisc => (D.coordinate b).im) (G k) (hG k).continuous
      (fun _ => rfl) (liftedDiscIterate P.map 0 k w)
    simpa only [hfixed] using h
  apply P.eventual_isometry_of_limit_set_distance_eq k (G k) (hlim k) (hG k) (hzero k)
    _ _ (isClosed_levelComponent _ (hc.comp (hG k).continuous) _) ⟨_, mem_levelComponent _ _⟩
    _ hm heq
  intro hmem
  exact havoid (by simpa only [hzero k] using hm hmem)

end MCWDClassification
