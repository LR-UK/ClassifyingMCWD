module
public import MCWDClassification.EventualDeckInclusions
public import MCWDClassification.PreferredLimitNonconstant
public import MCWDClassification.LimitGroupRadiusAlternative
public import MCWDClassification.LimitDeckDiscreteness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The independent geometric and radius clauses of Lemma 4.3, assembled
for the noncontracting (summable-defect) branch. The continuous-group
classification clause is deliberately separate. -/
theorem exists_limit_group_geometry
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut)
      (ψ : ∀ k, discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
      (Ψ : ∀ k, discDeckGroup (L.cover k) →* Γ),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ u, G k u = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧ IsTorsionFreeSubgroup Γ.toSubgroup ∧
      (∀ k γ u, L.map k (γ.val.val u) = (ψ k γ).val.val (L.map k u)) ∧
      (∀ k γ u, G k (γ.val.val u) = (Ψ k γ).val.val (G k u)) ∧
      (((Γ : Set DiscAut) = {1} ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
        ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
          ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∧
      (DiscreteTopology Γ ↔ F.EssentiallyThick) ∧
      (DiscreteTopology Γ ↔ ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) ∧
      (F.InfinitesimallyEventuallyIsometric → ∃ N : ℕ, ∀ k ≥ N,
        (∀ γ : discDeckGroup (L.cover k), (ψ k γ).val = γ.val) ∧
        (∀ γ : discDeckGroup (L.cover k), (Ψ k γ).val = γ.val)) := by
  have hs : Summable (fun i => 1 - F.distortion i z) := by
    by_contra hn
    exact hF ((F.infinitesimallyContracting_iff_at z).mpr
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => F.distortion_defect_nonneg n z)).mp hn))
  obtain ⟨G, hG, ht⟩ := L.exists_disc_limit_sequence_of_summable hs
  have hnc := L.limit_maps_nonconstant G (fun k => (hG k).1)
    (fun k => (hG k).2.1) (fun k => (hG k).2.2.2) ht
  obtain ⟨ψ, hψ⟩ := L.exists_deck_homs
  obtain ⟨Γ, Ψ, hg, _, hΨ, _, _⟩ := L.exists_geometric_limit_deck_homs hs ψ hψ G
    (fun k => (hG k).2.2.1) ht
  refine ⟨G, Γ, ψ, Ψ, ?_, ht, hg, L.limit_deck_torsionFree Γ hg,
    (fun k γ u => (hψ k γ u).symm), (fun k γ u => (hΨ k γ u).symm),
    L.limit_group_radius_alternative hs Γ hg,
    L.limit_discrete_iff_essentiallyThick hs Γ hg,
    L.limit_discrete_iff_radius_not_tendsto_zero hs Γ hg, ?_⟩
  · intro k
    exact ⟨(hG k).1, (hG k).2.1, hnc k, (hG k).2.2⟩
  · intro he
    exact L.eventually_deck_homs_eq_inclusions he G (fun k => (hG k).2.2.1)
      (fun k => (hG k).2.2.2) ψ hψ Γ Ψ hΨ

end MCWDClassification.PreferredDiscLift

