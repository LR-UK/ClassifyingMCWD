module
public import MCWDClassification.ThinLimitCommutation
public import MCWDClassification.LimitGroupGeometry
public import MCWDClassification.CommutingGroupClassification

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- Lemma 4.3, with limit maps and limit group constructed from the system.
The continuous-group clause uses the direct Mobius commutation proof. -/
theorem lemma_4_3 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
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
        (Γ : Set DiscAut) ∧
      IsTorsionFreeSubgroup Γ.toSubgroup ∧
      (∀ k γ u, L.map k (γ.val.val u) = (ψ k γ).val.val (L.map k u)) ∧
      (∀ k γ u, G k (γ.val.val u) = (Ψ k γ).val.val (G k u)) ∧
      (((Γ : Set DiscAut) = {1} ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
        ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
          ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∧
      (DiscreteTopology Γ ↔ F.EssentiallyThick) ∧
      (DiscreteTopology Γ ↔
        ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) ∧
      (¬ DiscreteTopology Γ →
        ConformallyConjugateToTranslations Γ translationHalfPlane ∨
          ∃ height : ℝ, 0 < height ∧
            ConformallyConjugateToTranslations Γ (translationStrip height)) ∧
      (F.InfinitesimallyEventuallyIsometric → ∃ N : ℕ, ∀ k ≥ N,
        (∀ γ : discDeckGroup (L.cover k), (ψ k γ).val = γ.val) ∧
        (∀ γ : discDeckGroup (L.cover k), (Ψ k γ).val = γ.val)) := by
  obtain ⟨G, Γ, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hzero, hevent⟩ :=
    L.exists_limit_group_geometry hF
  refine ⟨G, Γ, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hzero, ?_, hevent⟩
  intro hn
  have hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
    by_contra h
    exact hn (hzero.mpr h)
  exact commuting_nondiscrete_free_group_translation_classification Γ
    (fun e he a => L.limit_deck_fixed_point_free Γ hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (L.limit_commute_of_radius_tendsto_zero Γ hg hr) hn

end MCWDClassification
