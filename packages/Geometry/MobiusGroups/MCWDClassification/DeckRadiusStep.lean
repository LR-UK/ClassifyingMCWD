module
public import MCWDClassification.InjectivityDisplacement
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Injectivity on a set containing zero and a deck translate of zero
prevents that nonidentity deck map from being killed by propagation.
This is the nontriviality step in Lemma 4.3, original lines 764--775. -/
theorem deck_image_ne_one_of_injOn
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k : ℕ) (ψ : discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
    (hψ : ∀ γ u, (ψ γ).val.val (L.map k u) = L.map k (γ.val.val u))
    (S : Set unitDisc) (hinj : InjOn (L.map k) S) (hzero : discZero ∈ S)
    (γ : discDeckGroup (L.cover k)) (hγ : γ ≠ 1)
    (hmem : γ.val.val discZero ∈ S) : ψ γ ≠ 1 := by
  intro he
  have h := hψ γ discZero
  rw [he] at h
  have hfix : γ.val.val discZero = discZero := hinj hmem hzero h.symm
  exact discDeckGroup_fixed_point_free (L.cover k) γ hγ discZero hfix

/-- Schwarz--Pick bounds the next radius by half the original deck
displacement whenever that deck map survives propagation. -/
theorem next_radius_le_deck_displacement
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k : ℕ) (ψ : discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
    (hψ : ∀ γ u, (ψ γ).val.val (L.map k u) = L.map k (γ.val.val u))
    (γ : discDeckGroup (L.cover k)) (hγ : ψ γ ≠ 1) :
    injectivityRadius (L.cover (k + 1)) ((L.cover (k + 1)).projection discZero) ≤
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (γ.val.val discZero : ℂ) / 2) := by
  have hb := injectivityRadius_le_half_deck_displacement (L.cover (k + 1)) (ψ γ) hγ discZero
  have he := hψ γ discZero
  rw [L.map_zero] at he
  rw [he] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  have hdist := disc_distance_nonexpansive (L.holomorphic k) discZero (γ.val.val discZero)
  rw [L.map_zero] at hdist
  simpa only [discZero] using hdist

end MCWDClassification.PreferredDiscLift
