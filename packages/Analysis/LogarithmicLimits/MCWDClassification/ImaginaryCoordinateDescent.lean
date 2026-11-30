module
public import MCWDClassification.InvariantFunctionDescent
public import MCWDClassification.PreferredLiftData
public import MCWDClassification.TranslationModels

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- Real translations preserve the imaginary coordinate. Together with
G-equivariance, this supplies the invariance calculation at lines 1124–1130. -/
theorem existsUnique_imaginary_coordinate_descent (p : DiscCover M)
    (H : ClosedSubgroup DiscAut) (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃! u : C(M, ℝ), ∀ x, u (p.projection x) = (φ (G x)).im := by
  let g : C(unitDisc, ℝ) := ⟨fun x => (φ (G x)).im,
    Complex.continuous_im.comp (φ.continuous.comp G.continuous)⟩
  apply existsUnique_continuousMap_of_deckInvariant p g
  intro γ x
  change (φ (G (γ.val.val x))).im = (φ (G x)).im
  rw [hG]
  obtain ⟨t, ht⟩ := hφ (Ψ γ)
  simpa using congrArg Complex.im (ht (G x))

/-- Positivity of the coordinate on the model passes to its descended function. -/
theorem positive_of_imaginary_coordinate_descent (p : DiscCover M)
    (φ : unitDisc → ℂ) (G : unitDisc → unitDisc) (u : M → ℝ)
    (hu : ∀ x, u (p.projection x) = (φ (G x)).im)
    (hpos : ∀ x, 0 < (φ x).im) : ∀ y, 0 < u y := by
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [hu]
  exact hpos (G x)

/-- The functional identity in Theorem 5.1 follows from the preferred-lift
square and the limit-function recursion; harmonicity is a separate obligation. -/
theorem descended_coordinate_recursion (F : HyperbolicSystem) (z : F.U 0)
    (L : PreferredDiscLift F z) (φ : unitDisc → ℂ)
    (G : ℕ → unitDisc → unitDisc) (u : ∀ n, F.U n → ℝ)
    (hu : ∀ n x, u n ((L.cover n).projection x) = (φ (G n x)).im)
    (hG : ∀ n x, G n x = G (n + 1) (L.map n x)) :
    ∀ n y, u n y = u (n + 1) (F.map n y) := by
  intro n y
  obtain ⟨x, rfl⟩ := (L.cover n).surjective y
  have hproj : F.map n ((L.cover n).projection x) =
      (L.cover (n + 1)).projection (L.map n x) := congrFun (L.intertwines n) x
  rw [hproj, hu, hu, hG]

end MCWDClassification
