module
public import MCWDClassification.AnnularCompactLeafSubunions
public import MCWDClassification.AnnularJordanCoordinate
public import MCWDClassification.FoliationSaturation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The compact union of level components is the saturation by the chosen
foliation, using the previously proved whole-leaf identification. -/
theorem eventually_compact_chosen_leaf_subsaturations
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ τ : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (τ : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (D : ∀ n, SingularAnalyticFoliation (M n))
    (hD : ∀ n z, (D n).leaf ((p n).projection z) =
      (p n).projection '' levelComponent (fun a => (φ (G n a : ℂ)).im) z)
    (u : ∀ n, C(M n, ℝ))
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ S : Set unitDisc, IsCompact S → S ⊆ K →
      IsCompact ((D n).saturation ((p n).projection '' S)) := by
  have hc := eventually_compact_translation_leaf_subunions p G hG hlim H Ω hΩ
    φ ψ hφ.continuousOn hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne
    (fun n => u n) hu K hK hr hrR hR hKr
  have hj := eventually_jordan_leaves_with_descended_coordinate p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne D hD u hu
    K hK hr hrR hR hKr
  filter_upwards [hc, hj] with n hn hleaf
  intro S hS hSK
  have hcompact := hn S hS hSK
  have heq : (D n).saturation ((p n).projection '' S) =
      ⋃ z : S, levelComponent (u n) ((p n).projection z) := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, hy⟩
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, (hleaf z (hSK hz)).1 ▸ hy⟩
    · intro hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp hy
      exact ⟨(p n).projection z, ⟨z, z.property, rfl⟩, (hleaf z (hSK z.property)).1.symm ▸ hz⟩
  exact heq.symm ▸ hcompact

/-- Transfer compact saturation past the initial deck-group segment. -/
theorem eventually_compact_chosen_subsaturations_of_deck_tail
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ τ : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (τ : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (N : ℕ) (e : ∀ n, discDeckGroup (p (n + N)))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (D : ∀ n, SingularAnalyticFoliation (M n))
    (hD : ∀ n z, (D n).leaf ((p n).projection z) =
      (p n).projection '' levelComponent (fun a => (φ (G n a : ℂ)).im) z)
    (u : ∀ n, C(M n, ℝ))
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ S : Set unitDisc, IsCompact S → S ⊆ K →
      IsCompact ((D n).saturation ((p n).projection '' S)) := by
  have ht : TendstoLocallyUniformly (fun n => G (n + N)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := hlim v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat N).eventually hs⟩
  have htail := eventually_compact_chosen_leaf_subsaturations
    (fun n => p (n + N)) (fun n => G (n + N)) (fun n => hG (n + N)) ht
    H Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright htrans
    (fun n => Ψ (n + N)) (fun n => hΨ (n + N)) e he hne
    (fun n => D (n + N)) (fun n => hD (n + N))
    (fun n => u (n + N)) (fun n => hu (n + N)) K hK hr hrR hR hKr
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp htail
  apply eventually_atTop.mpr
  refine ⟨n₀ + N, ?_⟩
  intro n hnlarge
  have hN : N ≤ n := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + N := ⟨n - N, (Nat.sub_add_cancel hN).symm⟩
  subst n
  exact hn k (by omega)

end MCWDClassification
