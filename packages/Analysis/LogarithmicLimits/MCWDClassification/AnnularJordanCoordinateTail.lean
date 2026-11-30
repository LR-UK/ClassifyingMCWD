module
public import MCWDClassification.AnnularJordanCoordinate

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Discard the initial segment where nontrivial deck maps need not exist,
then transfer Jordan whole leaves back to the original system indices.
The tail is the one supplied by the thin-system small-deck construction. -/
theorem eventually_jordan_coordinate_leaves_of_deck_tail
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
    ∀ᶠ n in atTop, ∀ z ∈ K,
      (D n).leaf ((p n).projection z) =
        levelComponent (u n) ((p n).projection z) ∧
      TauCeti.IsJordanCurve ((D n).leaf ((p n).projection z)) ∧
      ∃ γ : discDeckGroup (p n), ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = γ.val.val z ∧
        (p n).projection '' range β = (D n).leaf ((p n).projection z) := by
  have ht : TendstoLocallyUniformly (fun n => G (n + N)) id atTop := by
    intro v hv a
    obtain ⟨s, hsa, hs⟩ := hlim v hv a
    exact ⟨s, hsa, (tendsto_add_atTop_nat N).eventually hs⟩
  have htail := eventually_jordan_leaves_with_descended_coordinate
    (fun n => p (n + N)) (fun n => G (n + N)) (fun n => hG (n + N)) ht
    H Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright htrans
    (fun n => Ψ (n + N)) (fun n => hΨ (n + N)) e he hne
    (fun n => D (n + N)) (fun n => hD (n + N))
    (fun n => u (n + N)) (fun n => hu (n + N)) K hK hr hrR hR hKr
  have ht' : ∀ᶠ n in atTop, ∀ z ∈ K,
      (D (n + N)).leaf ((p (n + N)).projection z) =
        levelComponent (u (n + N)) ((p (n + N)).projection z) ∧
      TauCeti.IsJordanCurve ((D (n + N)).leaf ((p (n + N)).projection z)) ∧
      ∃ γ : discDeckGroup (p (n + N)), ∃ β : C(Icc (0 : ℝ) 1, unitDisc),
        Injective β ∧ β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = γ.val.val z ∧
        (p (n + N)).projection '' range β = (D (n + N)).leaf ((p (n + N)).projection z) := by
    filter_upwards [htail] with n hn
    intro z hz
    obtain ⟨hlc, hc, β, hi, h0, h1, heq⟩ := hn z hz
    exact ⟨hlc, hc, e n, β, hi, h0, h1, heq⟩
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp ht'
  apply eventually_atTop.mpr
  refine ⟨n₀ + N, ?_⟩
  intro n hnlarge
  have hN : N ≤ n := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + N := ⟨n - N, (Nat.sub_add_cancel hN).symm⟩
  subst n
  exact hn k (by omega)

end MCWDClassification


