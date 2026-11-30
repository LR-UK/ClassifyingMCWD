module
public import MCWDClassification.LeafDistanceClassification
public import MCWDClassification.TranslationModelData
public import MCWDClassification.TwoFoliationSequences

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The foliations and their distance classification are constructed from
limit data. Only the upstream group commutativity input remains explicit;
no coordinate or foliation existence is assumed. The actual projected level-component formulas are retained for the numbered foliation statements. -/
theorem PreferredDiscLift.exists_identified_leaf_distance_classification_of_commute
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (htail : TendstoLocallyUniformly G id atTop)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hrec : ∀ k a, G k a = G (k + 1) (P.map k a))
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (hfree : ∀ e : H, e ≠ 1 → ∀ a : unitDisc, e.val.val a ≠ a)
    (hcomm : ∀ e f : H, Commute e.val f.val) (hnd : ¬ DiscreteTopology H) :
    ∃ (φ : unitDisc → ℂ) (C L : ∀ n, SingularAnalyticFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y))) := by
  classical
  obtain ⟨D⟩ := nonempty_translationModelData_of_commute H hfree hcomm hnd
  let φ : unitDisc → ℂ := fun a => D.coordinate a
  have hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := by
    intro a
    exact (D.analytic a a.property).differentiableAt.mdifferentiableAt.comp a
      (mdifferentiable_subtype_val unitDisc a)
  have hφinj : Injective φ := by
    intro a b hab
    apply Subtype.ext
    simpa only [φ, D.left_inverse a a.property, D.left_inverse b b.property] using
      congrArg D.inverse hab
  have hex (n : ℕ) : ∃ C L : SingularAnalyticFoliation (F.U n),
      (∀ a, C.leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
      (∀ a, L.leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) := by
    apply exists_projected_coordinate_foliations (P.cover n) (φ ∘ G n) (hφhol.comp (hG n))
    · exact coordinate_comp_nonconstant φ hφinj
        (⟨G n, (hG n).continuous⟩ : C(unitDisc, unitDisc)) (hGn n)
    · intro γ
      obtain ⟨t, ht⟩ := D.action (Ψ n γ)
      refine ⟨t, ?_⟩
      intro a
      dsimp only [comp_apply, φ]
      rw [hequiv n γ a, ht]
  choose C L hC hL using hex
  refine ⟨φ, C, L, hφhol, hφinj, D.action, D.full, hC, hL, ?_⟩
  intro x y hne
  have hmodel : (∃ q : Circle, φ = fun v : unitDisc => boundaryCayley q v) ∨
      ∃ (q : Circle) (r : ℝ), φ = fun v : unitDisc => boundaryStrip q r v := by
    rcases D.model with ⟨q, hq⟩ | ⟨q, r, hq⟩
    · exact Or.inl ⟨q, funext (fun v => congrFun hq v)⟩
    · exact Or.inr ⟨q, r, funext (fun v => congrFun hq v)⟩
  exact P.leaf_distance_classification_of_limit_data G hG htail hlim hrec H hgroups Ψ hequiv
    D.domain D.convex D.coordinate D.inverse D.inverse_analytic.continuousOn
    D.mapsTo D.inverse_mapsTo D.left_inverse D.right_inverse D.action D.full C hC
    hφhol φ hmodel hφhol hφinj D.action D.full L hL x y hne

end MCWDClassification

