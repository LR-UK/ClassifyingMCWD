module
public import MCWDClassification.PeriodicRealPhase
public import MCWDClassification.PositiveTranslationPeriod
public import MCWDClassification.PreferredOrbitDistanceLimits

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The existing cyclic covering-period theorem, in the disc-coordinate
form used by the limit-map foliation construction. -/
theorem exists_positive_disc_coordinate_period
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (φ : unitDisc → ℂ) (hφi : Injective φ)
    (htrans : ∀ γ : discDeckGroup p, ∃ r : ℝ, ∀ a,
      φ (γ.val.val a) = φ a + (r : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ ∀ a b : unitDisc,
      p.projection a = p.projection b ↔
        ∃ k : ℤ, φ b = φ a + ((k • t : ℝ) : ℂ) := by
  let Φ : ℂ → ℂ := planeExtension φ
  have hi : InjOn Φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have h : φ ⟨a, ha⟩ = φ ⟨b, hb⟩ :=
      (planeExtension_coe φ ⟨a, ha⟩).symm.trans
        (hab.trans (planeExtension_coe φ ⟨b, hb⟩))
    exact congrArg Subtype.val (hφi h)
  have htΦ : ∀ γ : discDeckGroup p, ∃ r : ℝ, ∀ a : unitDisc,
      Φ (γ.val.val a : ℂ) = Φ (a : ℂ) + (r : ℂ) := by
    intro γ
    obtain ⟨r, hr⟩ := htrans γ
    exact ⟨r, fun a => by simpa only [Φ, planeExtension_coe] using hr a⟩
  obtain ⟨t, ht, hp⟩ := exists_covering_translation_period p Φ hi htΦ
  have hperiod (a b : unitDisc) : p.projection a = p.projection b ↔
      ∃ k : ℤ, φ b = φ a + ((k • t : ℝ) : ℂ) := by
    simpa only [Φ, planeExtension_coe] using hp a b
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · refine ⟨-t, neg_pos.mpr hneg, fun a b => ?_⟩
    rw [int_translation_neg_iff]
    exact hperiod a b
  · exact ⟨t, hpos, hperiod⟩

/-- Once the lifted initial orbit has stabilised, a nontrivial cyclic late
covering period gives a continuous initial transverse phase. Its fibres
have nonconstant local holomorphic models. This supplies a global first
integral for the paper's connected-component uniqueness argument, without
assuming a globally real-valued transverse coordinate. -/
theorem PreferredDiscLift.exists_phase_of_stabilised_lift
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z) (N : ℕ)
    [IsCyclic (discDeckGroup (P.cover N))] [Nontrivial (discDeckGroup (P.cover N))]
    (φ : unitDisc → ℂ) (Q : unitDisc → unitDisc) (hφi : Injective φ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (φ ∘ Q))
    (hqn : ¬ ∃ c : ℂ, ∀ a, φ (Q a) = c)
    (htrans : ∀ γ : discDeckGroup (P.cover N), ∃ r : ℝ, ∀ a,
      φ (γ.val.val a) = φ a + (r : ℂ))
    (hproj : ∀ a, (P.cover N).projection (Q a) = F.orbit ((P.cover 0).projection a) N) :
    ∃ (t : ℝ) (v : C(F.U 0, ℂ)), 0 < t ∧
      (∀ a, v ((P.cover 0).projection a) = translationExp t ((φ (Q a)).re : ℂ)) ∧
      ∀ a, ∃ (V : Set (F.U 0)) (r : F.U 0 → ℂ), IsOpen V ∧ a ∈ V ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) r V ∧
        (∀ x ∈ V, ¬ ∃ c : ℂ, r =ᶠ[𝓝 x] (fun _ => c)) ∧
        ∀ x ∈ V, ∀ y ∈ V, v x = v y ↔ (r x).im = (r y).im := by
  obtain ⟨t, ht, hperiod⟩ := exists_positive_disc_coordinate_period (P.cover N) φ hφi htrans
  let g : C(unitDisc, ℂ) := ⟨fun a => translationExp t ((φ (Q a)).re : ℂ),
    (continuous_translationExp t).comp
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hq.continuous))⟩
  have hinv : ∀ γ : discDeckGroup (P.cover 0), ∀ a, g (γ.val.val a) = g a := by
    intro γ a
    change translationExp t ((φ (Q (γ.val.val a))).re : ℂ) =
      translationExp t ((φ (Q a)).re : ℂ)
    apply (translationExp_real_eq_iff t (ne_of_gt ht) _ _).mpr
    have hfibre : (P.cover N).projection (Q a) = (P.cover N).projection (Q (γ.val.val a)) := by
      rw [hproj, hproj, γ.property a]
    obtain ⟨k, hk⟩ := (hperiod (Q a) (Q (γ.val.val a))).mp hfibre
    exact ⟨k, by simpa only [Complex.add_re, Complex.ofReal_re, zsmul_eq_mul]
      using congrArg Complex.re hk⟩
  obtain ⟨v, hv, _⟩ := existsUnique_continuousMap_of_deckInvariant (P.cover 0) g hinv
  refine ⟨t, v, ht, hv, ?_⟩
  exact local_holomorphic_models_of_descended_real_phase (P.cover 0) (φ ∘ Q)
    hq hqn t ht v hv

end MCWDClassification
