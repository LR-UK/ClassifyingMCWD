module
public import MCWDClassification.PreferredLimitEventualIsometry
public import MCWDClassification.GeometricLimitDeckHomomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The final paragraph of Lemma 4.3 (original line 788): on an identity
tail, both the one-step and limiting deck homomorphisms are inclusions.
Equality is stated in Aut(D), since their subgroup codomains differ. -/
theorem eventually_deck_homs_eq_inclusions
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric)
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hc : ∀ k, G k = G (k + 1) ∘ L.map k)
    (ψ : ∀ k, discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
    (hψ : ∀ k γ u, (ψ k γ).val.val (L.map k u) = L.map k (γ.val.val u))
    (Γ : ClosedSubgroup DiscAut) (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ)
    (hΨ : ∀ k γ u, (Ψ k γ).val.val (G k u) = G k (γ.val.val u)) :
    ∃ N : ℕ, ∀ k ≥ N,
      (∀ γ : discDeckGroup (L.cover k), (ψ k γ).val = γ.val) ∧
      (∀ γ : discDeckGroup (L.cover k), (Ψ k γ).val = γ.val) := by
  have hm := L.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hF
  have hg := (L.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hc).mp hF
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.and hg)
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hmk, hgk⟩ := hN k hk
  constructor
  · intro γ
    apply Subtype.ext
    apply Homeomorph.ext
    intro u
    simpa only [hmk, id_eq] using hψ k γ u
  · intro γ
    apply Subtype.ext
    apply Homeomorph.ext
    intro u
    simpa only [hgk, id_eq] using hΨ k γ u

end MCWDClassification.PreferredDiscLift
