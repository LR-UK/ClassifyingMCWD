module
public import MCWDClassification.AnnularReturningCoordinates
public import MCWDClassification.EventualDownstairsPeriodBounds
public import MCWDClassification.DeckReturnAndShift

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual eventual rectangular-seed construction yields conformal
annuli downstairs. No strip coordinate or stabilizer is assumed: both
are supplied by the preceding actual-system construction. -/
theorem exists_downstairs_annuli_with_diverging_modulus_with_bounded_seeds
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
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < seedRadius}) ∧ ∀ R : ℝ, ∀ᶠ n in atTop,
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
          R ≤ roundAnnulusModulus ρ 1 := by
  obtain ⟨seedRadius, hseed0, hseed1, V, hseed, hV⟩ := exists_eventual_downstairs_annulus_period_bounds_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ hucont
  have hzero := (intertwined_deck_translationParameter_tendsto_zero
    p G hlim H φ hφ htrans Ψ hΨ e he).abs
  refine ⟨seedRadius, hseed0, hseed1, V, hseed, ?_⟩
  intro R
  have hd : 0 < max R 0 + 1 := by positivity
  have hsmall := hzero.eventually (gt_mem_nhds
    (by simpa only [abs_zero] using (div_pos (sub_pos.mpr hlr) hd)))
  filter_upwards [hV, hsmall] with n hn hnsmall
  obtain ⟨hVn, hVi, hcoords⟩ := hn
  refine ⟨hVn, hVi, ?_⟩
  intro z hz
  obtain ⟨B, hB, hc, t, ρ, F, ht, hρ, hρ1, hFs, hFt, hFh, hFih, hmod, hbound⟩ := hcoords z hz
  refine ⟨B, hB, hc, t, ρ, F, ht, hρ, hρ1, hFs, hFt, hFh, hFih, hmod, ?_⟩
  rw [hmod]
  apply le_of_lt
  apply (lt_div_iff₀ ht).2
  have hsmallt : t < (r - l) / (max R 0 + 1) := lt_of_le_of_lt hbound hnsmall
  have hmul := (lt_div_iff₀ hd).mp hsmallt
  have hb : R ≤ max R 0 := le_max_left _ _
  nlinarith


theorem exists_downstairs_annuli_with_diverging_modulus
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
    ∃ V : ℕ → Set unitDisc, ∀ R : ℝ, ∀ᶠ n in atTop,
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
          R ≤ roundAnnulusModulus ρ 1 := by
  obtain ⟨seedRadius, hseed0, hseed1, V, hseed, hV⟩ := exists_downstairs_annuli_with_diverging_modulus_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ hucont
  exact ⟨V, hV⟩

end MCWDClassification
