module
public import MCWDClassification.AnnularReturningBands
public import MCWDClassification.HorizontalBandHomeomorph

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual open lifted-leaf union has a horizontal-band homeomorphism,
with exactly the coordinate used in the paper. -/
theorem exists_annular_returning_band_homeomorph_with_bounded_seeds
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r})
    (hlr : l < r)
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ))) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < R}) ∧ ∀ᶠ n in atTop,
      IsOpen (V n) ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      ∃ A : TopologicalSpace.Opens unitDisc,
        (A : Set unitDisc) = (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
        (∀ x ∈ V n, x ∈ A ∧ (e n).val.val x ∈ A) ∧
        ∃ E : A ≃ₜ openHorizontalBand l r, ∀ x : A, (E x : ℂ) = φ (G n x : ℂ) := by
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ := exists_annular_open_lifted_band_coordinates_with_return_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect
  have him : Complex.im '' interior S = Ioo l r := by
    rw [hrect]
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2.2
    · intro ht
      refine ⟨⟨(a + b) / 2, t⟩, ?_, rfl⟩
      exact ⟨by dsimp; linarith, by dsimp; linarith, ht⟩
  refine ⟨R, hR0, hR1, V, hVR, ?_⟩
  filter_upwards [hV] with n hn
  let A : TopologicalSpace.Opens unitDisc :=
    ⟨⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x, hn.2.2.1⟩
  refine ⟨hn.1, hn.2.1, A, rfl, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_iUnion₂.mpr ⟨x, hx, mem_levelComponent _ x⟩,
      mem_iUnion₂.mpr ⟨x, hx, hn.2.2.2.2.2 x hx⟩⟩
  apply exists_horizontal_band_coordinate_homeomorph (fun x => φ (G n x : ℂ))
    (hholφ.comp (hG n)) A hn.2.2.2.1 l r hlr
  change (fun x => φ (G n x : ℂ)) ''
    (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) = _
  rw [hn.2.2.2.2.1, him]
  rfl


theorem exists_annular_returning_band_homeomorph
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r})
    (hlr : l < r)
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ))) :
    ∃ V : ℕ → Set unitDisc, ∀ᶠ n in atTop,
      IsOpen (V n) ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      ∃ A : TopologicalSpace.Opens unitDisc,
        (A : Set unitDisc) = (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
        (∀ x ∈ V n, x ∈ A ∧ (e n).val.val x ∈ A) ∧
        ∃ E : A ≃ₜ openHorizontalBand l r, ∀ x : A, (E x : ℂ) = φ (G n x : ℂ) := by
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ := exists_annular_returning_band_homeomorph_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ
  exact ⟨V, hV⟩

end MCWDClassification
