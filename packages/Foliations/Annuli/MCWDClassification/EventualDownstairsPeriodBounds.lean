module
public import MCWDClassification.AnnularReturningCoordinates
public import MCWDClassification.BandAnnulusPeriodBound

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual eventual rectangular-seed construction yields conformal
annuli downstairs. No strip coordinate or stabilizer is assumed: both
are supplied by the preceding actual-system construction. -/
theorem exists_eventual_downstairs_annulus_period_bounds_with_bounded_seeds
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
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ)))
    (hucont : ∀ n, Continuous (u n)) :
    ∃ seedRadius : ℝ, 0 < seedRadius ∧ seedRadius < 1 ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < seedRadius}) ∧ ∀ᶠ n in atTop,
      (V n).Nonempty ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      ∀ z ∈ V n, ∃ B : TopologicalSpace.Opens (M n),
        (B : Set (M n)) = connectedComponentIn
          {y | l < u n y ∧ u n y < r} ((p n).projection z) ∧
        IsConnected (B : Set (M n)) ∧
        ∃ (t ρ : ℝ) (F : OpenPartialHomeomorph B ℂ),
          0 < t ∧ 0 < ρ ∧ ρ < 1 ∧ F.source = univ ∧
          F.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F F.source ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F.symm F.target ∧
          roundAnnulusModulus ρ 1 = (r - l) / t ∧
          t ≤ |translationParameter φ (Ψ n (e n)).val| := by
  obtain ⟨seedRadius, hseed0, hseed1, V, hseed, hV⟩ := exists_annular_returning_band_homeomorph_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ
  refine ⟨seedRadius, hseed0, hseed1, V, hseed, ?_⟩
  filter_upwards [hV, hne] with n hn hnn
  obtain ⟨hVo, hVi, A, hA, hret, E, hE⟩ := hn
  have hSn : (interior S).Nonempty := by
    rw [hrect]
    refine ⟨⟨(a+b)/2, (l+r)/2⟩, ?_⟩
    change a < (a+b)/2 ∧ (a+b)/2 < b ∧ l < (l+r)/2 ∧ (l+r)/2 < r
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hVn : (V n).Nonempty := by
    have hh : ((fun x => φ (G n x : ℂ)) '' V n).Nonempty := hVi.symm ▸ hSn
    exact hh.of_image
  refine ⟨hVn, hVi, ?_⟩
  intro z hz
  have ht : ∀ δ : discDeckGroup (p n), ∃ t : ℝ, ∀ x : unitDisc,
      φ (G n (δ.val.val x) : ℂ) = φ (G n x : ℂ) + (t : ℂ) := by
    intro δ
    obtain ⟨t, ht⟩ := htrans (Ψ n δ).val (Ψ n δ).property
    exact ⟨t, fun x => by rw [hΨ, ht]⟩
  obtain ⟨B, hB, hc, _, t, ρ, F, ht0, hρ0, hρ1, hFs, hFt, _, hFh, hFih, hmod, hbound⟩ :=
    coordinate_band_descends_to_annulus_with_period_bound (p n) (u n) (hucont n)
      (fun x => φ (G n x : ℂ)) (hholφ.comp (hG n)) (hu n)
      A l r hlr E hE z (hret z hz).1 (e n) hnn (hret z hz).2
      (translationParameter φ (Ψ n (e n)).val)
      (fun x => by
        rw [hΨ, translationParameter_spec φ (Ψ n (e n)).val
          (htrans (Ψ n (e n)).val (Ψ n (e n)).property)]) ht
  exact ⟨B, hB, hc, t, ρ, F, ht0, hρ0, hρ1, hFs, hFt, hFh, hFih, hmod, hbound⟩


theorem exists_eventual_downstairs_annulus_period_bounds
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
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ)))
    (hucont : ∀ n, Continuous (u n)) :
    ∃ V : ℕ → Set unitDisc, ∀ᶠ n in atTop,
      (V n).Nonempty ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      ∀ z ∈ V n, ∃ B : TopologicalSpace.Opens (M n),
        (B : Set (M n)) = connectedComponentIn
          {y | l < u n y ∧ u n y < r} ((p n).projection z) ∧
        IsConnected (B : Set (M n)) ∧
        ∃ (t ρ : ℝ) (F : OpenPartialHomeomorph B ℂ),
          0 < t ∧ 0 < ρ ∧ ρ < 1 ∧ F.source = univ ∧
          F.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F F.source ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F.symm F.target ∧
          roundAnnulusModulus ρ 1 = (r - l) / t ∧
          t ≤ |translationParameter φ (Ψ n (e n)).val| := by
  obtain ⟨seedRadius, hseed0, hseed1, V, hseed, hV⟩ := exists_eventual_downstairs_annulus_period_bounds_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ hucont
  exact ⟨V, hV⟩

end MCWDClassification
