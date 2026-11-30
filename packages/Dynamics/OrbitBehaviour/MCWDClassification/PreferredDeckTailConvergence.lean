module
public import MCWDClassification.NearIdentityDeckConvergence
public import MCWDClassification.PreferredFiniteTailConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The uniform-closeness assertion for finite propagated deck maps,
expressed along arbitrary starting times and lengths and convergent inputs. -/
theorem selected_deck_iterates_tendsto
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (ψ : ∀ n, discDeckGroup (L.cover n) →* discDeckGroup (L.cover (n + 1)))
    (hψ : ∀ n γ x, (ψ n γ).val.val (L.map n x) = L.map n (γ.val.val x))
    (start len : ℕ → ℕ) (hstart : Tendsto start atTop atTop)
    (γ : ∀ j, discDeckGroup (L.cover (start j))) (A : DiscAut)
    (hγ : Tendsto (fun j => (γ j).val) atTop (𝓝 A)) :
    Tendsto (fun j => (deckHomIterate F L.cover ψ (start j) (len j) (γ j)).val)
      atTop (𝓝 A) := by
  have hg : TendstoLocallyUniformly
      (fun j => liftedDiscIterate L.map (start j) (len j)) id atTop := by
    apply (locallyUniform_disc_iff_planeExtension _ _).mpr
    apply (L.selected_iterate_maps_tendsto_id hs start len hstart).congr_right
    intro x hx
    exact (planeExtension_coe (fun u : unitDisc => (u : ℂ)) (⟨x, hx⟩ : unitDisc)).symm
  exact discAut_tendsto_of_nearIdentity_intertwining _ hg _ _ A hγ
    (fun j x => deckHomIterate_intertwines F L.cover L.map ψ hψ
      (start j) (len j) (γ j) x)

end MCWDClassification.PreferredDiscLift
