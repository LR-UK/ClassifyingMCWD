module
public import MCWDClassification.AnnularNontriviality
public import MCWDClassification.Sections.Section04Homomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The small-transformations setup of Theorem 4.7, original lines 901--910,
for the limit maps and homomorphisms supplied by Lemma 4.3. The finite
prefix is removed explicitly; no nontrivial deck map is assumed at early
simply connected stages. -/
theorem exists_annular_small_deck_setup
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut)
      (Ψ : ∀ n, discDeckGroup (P.cover n) →* Γ),
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n) ∧ G n discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ a, G n a = c) ∧
        TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop ∧
        G n = G (n + 1) ∘ P.map n) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (Γ : Set DiscAut) ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
      (ConformallyConjugateToTranslations Γ translationHalfPlane ∨
        ∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations Γ (translationStrip height)) ∧
      ∃ N : ℕ, ∃ γ : ∀ n, discDeckGroup (P.cover (n + N)),
        (∀ n, γ n ≠ 1) ∧
        Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
        (∀ᶠ n in atTop, Ψ (n + N) (γ n) ≠ 1) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          MapsTo (γ n).val.val
            {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R}
            {a : unitDisc | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < R + ε}) := by
  obtain ⟨G, Γ, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hzero, hmodels, hevent⟩ :=
    lemma_4_3 F z P hF
  have hn : ¬ DiscreteTopology Γ := fun hd => (hthick.mp hd) hthin
  have hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
    by_contra h
    exact hn (hzero.mpr h)
  obtain ⟨N, γ, hγ, hγt⟩ := P.exists_small_deck_tail_of_radius_tendsto_zero hr
  refine ⟨G, Γ, Ψ, hG, ht, hg, hΨ, hmodels hn, N, γ, hγ, hγt, ?_, ?_⟩
  · have htN : TendstoLocallyUniformly (fun n => G (n + N)) id atTop :=
      by
        intro u hu a
        obtain ⟨t, hta, htu⟩ := ht u hu a
        exact ⟨t, hta, (tendsto_add_atTop_nat N).eventually htu⟩
    have hi := eventually_limit_deck_image_ne_one (fun n => P.cover (n + N))
      (fun n => G (n + N)) (fun n => (hG (n + N)).1) htN γ hγt
      (Eventually.of_forall hγ)
      (fun n => Γ.subtype.comp (Ψ (n + N))) (fun n a b => hΨ (n + N) a b)
    exact hi.mono (fun n hne heq => hne (congrArg Subtype.val heq))
  · intro R ε hε
    exact eventually_discAut_mapsTo_larger_disc (fun n => (γ n).val) hγt R ε hε

end MCWDClassification.PreferredDiscLift

