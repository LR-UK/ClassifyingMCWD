module
public import MCWDClassification.ConstructedLeafContraction
public import MCWDClassification.TranslationLeafEventualIsometry
public import MCWDClassification.OrbitDistanceAlternatives

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The revised leaf-dynamics conclusions assembled from the preceding
limit-map, group, coordinate and projected-foliation constructions.
Upstream existence and classification are not claimed by this lemma. -/
theorem PreferredDiscLift.leaf_distance_classification_of_limit_data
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
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a)
    (hr : ∀ a ∈ Ω, φ (ψ a) = a)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ a : unitDisc,
      φ (γ.val.val a) = φ a + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ a : unitDisc,
      φ (γ.val.val a) = φ a + (t : ℂ))
    (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b : unitDisc => (φ (G n b)).im) a)
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a : unitDisc => φ a))
    (μ : unitDisc → ℂ)
    (hmodel : (∃ q : Circle, μ = fun v : unitDisc => boundaryCayley q v) ∨
      ∃ (q : Circle) (r : ℝ), μ = fun v : unitDisc => boundaryStrip q r v)
    (hμhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) μ) (hμinj : Injective μ)
    (hμtrans : ∀ γ : H, ∃ t : ℝ, ∀ a, μ (γ.val.val a) = μ a + (t : ℂ))
    (hμfull : ∀ t : ℝ, ∃ γ : H, ∀ a, μ (γ.val.val a) = μ a + (t : ℂ))
    (L : ∀ n, SingularAnalyticFoliation (F.U n))
    (hL : ∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b : unitDisc => (φ (G n b)).re) a)
    (x y : F.U 0) (hne : ∀ n, F.orbit x n ≠ F.orbit y n) :
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y))) := by
  have hc := P.contraction_iff_eventually_same_constructed_leaf G hG htail (hlim 0)
    hrec H hgroups Ψ hequiv Ω hΩ φ ψ hψ hmφ hmψ hl hr htrans hfull C hleaf x y
  refine ⟨hc, ?_, ?_⟩
  · intro hF
    have hinj : Injective (fun a : unitDisc => φ a) := by
      intro a b hab
      apply Subtype.ext
      simpa only [hl a a.property, hl b b.property] using congrArg ψ hab
    have hcompat : ∀ k, G k = G (k + 1) ∘ P.map k := fun k => funext (hrec k)
    exact (F.eventually_constant_distance_iff_positive_constant x y hne).symm.trans
      (P.eventually_constant_iff_same_translation_perpendicular_leaf G hlim hcompat
        H hgroups Ψ hequiv μ hmodel hμtrans hμfull hμhol hμinj
        (fun a : unitDisc => φ a) hφhol hinj htrans hfull L hL hF x y)
  · intro h
    exact ⟨(F.orbitDistanceLimit_pos_iff_not_contracting x y).mpr (fun hzero => h (hc.mp hzero)),
      F.orbitDistance_tendsto_limit x y⟩

end MCWDClassification
