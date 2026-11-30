module
public import MCWDClassification.PreferredProjectedLeafDistance

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Pointed Schwarz--Pick gives the set-distance inequality used in the
last step of the manuscript's leaf-distance chain. -/
theorem disc_set_distance_le_of_mapsTo
    (g : unitDisc → unitDisc) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hzero : g discZero = discZero) (S T : Set unitDisc)
    (hne : S.Nonempty) (hm : MapsTo g S T) :
    sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' T) ≤
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' S) := by
  have hbelow : BddBelow ((fun b : unitDisc =>
      RiemannDynamics.hyperbolicDistDisk 0 b) '' T) :=
    ⟨0, by rintro r ⟨b, hb, rfl⟩; exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
  apply le_csInf (hne.image _)
  rintro r ⟨b, hb, rfl⟩
  have hsp := disc_distance_nonexpansive hg discZero b
  rw [hzero] at hsp
  exact (csInf_le hbelow ⟨g b, hm hb, rfl⟩).trans hsp

/-- The entire comparison chain in equation leafdistances (update 4,
lines 884--895), with both lifted leaves given by their connected level
components. The projection equality uses the proved compact-local argument. -/
theorem PreferredDiscLift.eventually_contracting_leaf_distance_chain
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    {H : ClosedSubgroup DiscAut} (D : TranslationModelData H)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hzero : ∀ n, G n discZero = discZero)
    (htail : TendstoLocallyUniformly G id atTop)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (w : unitDisc) :
    ∀ᶠ n in atTop,
      let S := levelComponent (fun b : unitDisc => (D.coordinate (G n b)).im)
        (liftedDiscIterate P.map 0 n w)
      let T := levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w)
      let down := sInf ((fun y => coverDistance (P.cover n)
        ((P.cover n).projection discZero) y) '' ((P.cover n).projection '' S))
      let up := sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' S)
      down ≤ coverDistance (P.cover n) ((P.cover n).projection discZero)
        ((P.cover n).projection (liftedDiscIterate P.map 0 n w)) ∧
      down = up ∧
      sInf ((fun b : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 b) '' T) ≤ up := by
  filter_upwards [P.eventually_projected_contracting_leaf_distance D G hG htail hrec Ψ hequiv w]
    with n hn
  dsimp only at hn ⊢
  refine ⟨?_, hn, ?_⟩
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨y, hy, rfl⟩
      exact coverDistance_nonneg _ _ _
    · exact ⟨_, ⟨_, mem_levelComponent _ _, rfl⟩, rfl⟩
  · apply disc_set_distance_le_of_mapsTo (G n) (hG n) (hzero n) _ _
      ⟨_, mem_levelComponent _ _⟩
    intro b hb
    have hlevel := coordinate_levelComponent_eq_level D.domain D.convex D.coordinate D.inverse
      D.inverse_analytic.continuousOn D.mapsTo D.inverse_mapsTo D.left_inverse D.right_inverse
      Complex.imLm (G 0 w)
    change levelComponent (fun b : unitDisc => (D.coordinate b).im) (G 0 w) =
      {b : unitDisc | (D.coordinate b).im = (D.coordinate (G 0 w)).im} at hlevel
    rw [hlevel]
    have hbval := levelComponent_subset
      (fun b : unitDisc => (D.coordinate (G n b)).im) (liftedDiscIterate P.map 0 n w) hb
    have hfixed : G n (liftedDiscIterate P.map 0 n w) = G 0 w := by
      simpa only [Nat.zero_add] using (P.limit_factor_through_iterate G hrec 0 n w).symm
    simpa only [Set.mem_ofPred_eq, hfixed] using hbval

end MCWDClassification
