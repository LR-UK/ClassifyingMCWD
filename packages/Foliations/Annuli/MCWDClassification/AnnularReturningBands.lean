module
public import MCWDClassification.AnnularBandDeckReturn
public import MCWDClassification.LiftedBandDeckOpenness

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- For a rectangular model seed, the actual lifted-leaf union is open.
The integer deck return and the vanishing nonzero translation shift are
obtained from the covering system, not assumed as band properties. -/
theorem exists_annular_open_lifted_band_coordinates_with_return_with_bounded_seeds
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
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r}) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < R}) ∧ ∀ᶠ n in atTop,
      IsOpen (V n) ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      IsOpen (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
      InjOn (fun x => φ (G n x : ℂ))
        (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
      (fun x => φ (G n x : ℂ)) ''
        (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) =
        {w : ℂ | w.im ∈ Complex.im '' interior S} ∧
      (∀ x ∈ V n, (e n).val.val x ∈
        levelComponent (fun y => (φ (G n y : ℂ)).im) x) := by
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ :=
    exists_annular_lifted_band_coordinates_with_deck_return p G hG hlim H Ω hΩ
      φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
  have hiφ : InjOn φ (ball (0 : ℂ) 1) := by
    intro x hx y hy heq
    exact (hl x hx).symm.trans ((congrArg ψ heq).trans (hl y hy))
  have hnon := eventually_limit_deck_image_ne_one p G hG hlim e he hne
    (fun n => H.toSubgroup.subtype.comp (Ψ n)) (fun n γ x => hΨ n γ x)
  have ht := intertwined_deck_translationParameter_tendsto_zero p G hlim
    H φ hφ htrans Ψ hΨ e he
  have hsmall : ∀ᶠ n in atTop, |translationParameter φ (Ψ n (e n)).val| < b - a := by
    have hh := ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < b - a by simp; linarith))
    exact hh
  refine ⟨R, hR0, hR1, V, hVR, ?_⟩
  filter_upwards [hV, hnon, hsmall] with n hn hnn hsn
  have hne' : Ψ n (e n) ≠ 1 := fun heq => hnn (congrArg Subtype.val heq)
  let E : ℤ → unitDisc ≃ₜ unitDisc := fun k => ((e n) ^ k).val.val
  have hshift : ∀ (k : ℤ) x, φ (G n (E k x) : ℂ) = φ (G n x : ℂ) +
      ((k : ℝ) * translationParameter φ (Ψ n (e n)).val : ℝ) := by
    intro k x
    change φ (G n (((e n) ^ k).val.val x) : ℂ) = _
    rw [hΨ]
    have hs := translationParameter_spec φ (Ψ n ((e n) ^ k)).val
      (htrans (Ψ n ((e n) ^ k)).val (Ψ n ((e n) ^ k)).property) (G n x)
    rw [map_zpow, translationParameter_zpow H φ htrans] at hs
    simpa only [zsmul_eq_mul, map_zpow] using hs
  have hopen := level_saturation_eq_open_deck_union (fun x => φ (G n x : ℂ))
    (V n) hn.1 E (translationParameter φ (Ψ n (e n)).val)
    (translationParameter_ne_zero H φ hiφ htrans (Ψ n (e n)) hne') hshift
    (fun k x hx => hn.2.2.2.2 x hx k) hn.2.2.1 a b l r hsn
    (hn.2.1.trans hrect)
  refine ⟨hn.1, hn.2.1, hopen.2, hn.2.2.1, hn.2.2.2.1, ?_⟩
  intro x hx
  simpa only [zpow_one] using hn.2.2.2.2 x hx (1 : ℤ)


theorem exists_annular_open_lifted_band_coordinates_with_return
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
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r}) :
    ∃ V : ℕ → Set unitDisc, ∀ᶠ n in atTop,
      IsOpen (V n) ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      IsOpen (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
      InjOn (fun x => φ (G n x : ℂ))
        (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) ∧
      (fun x => φ (G n x : ℂ)) ''
        (⋃ x ∈ V n, levelComponent (fun y => (φ (G n y : ℂ)).im) x) =
        {w : ℂ | w.im ∈ Complex.im '' interior S} ∧
      (∀ x ∈ V n, (e n).val.val x ∈
        levelComponent (fun y => (φ (G n y : ℂ)).im) x) := by
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ := exists_annular_open_lifted_band_coordinates_with_return_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect
  exact ⟨V, hV⟩

end MCWDClassification
