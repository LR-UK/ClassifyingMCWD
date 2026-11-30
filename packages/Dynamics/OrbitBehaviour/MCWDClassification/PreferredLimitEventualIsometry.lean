module
public import MCWDClassification.PreferredMapIdentity
public import MCWDClassification.DiscPreferredLimitSequence
public import MCWDClassification.PreferredLiftClassification

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- Lemma 4.1, lines 687--691: an identity tail of preferred maps has
identity limits. Conversely, compatibility of consecutive identity limits
forces the intervening preferred map to be the identity. -/
theorem infinitesimallyEventuallyIsometric_iff_eventually_limit_id
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ L.map k) :
    F.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id := by
  rw [L.infinitesimallyEventuallyIsometric_iff_eventually_map_id]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨N, fun k hk => ?_⟩
    funext x
    have ht := (tendstoLocallyUniformlyOn_univ.mpr (hlim k)).tendsto_at (mem_univ x)
    have he (n : ℕ) : liftedDiscIterate L.map k n = id :=
      L.iterate_eq_id_of_tail_map_id k (fun j hj => hN j (hk.trans hj)) n
    simp only [he, id_eq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨N, fun k hk => ?_⟩
    have hc := hcompat k
    rw [hN k hk, hN (k + 1) (hk.trans (Nat.le_succ k))] at hc
    simpa only [Function.id_comp] using hc.symm

/-- The same eventual-limit criterion for the lifted system, via the
already checked Proposition 3.3 classification transfer. -/
theorem lifted_infinitesimallyEventuallyIsometric_iff_eventually_limit_id
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ L.map k) :
    L.toSystem.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id :=
  L.infinitesimallyEventuallyIsometric_iff.trans
    (L.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hcompat)

end MCWDClassification.PreferredDiscLift

