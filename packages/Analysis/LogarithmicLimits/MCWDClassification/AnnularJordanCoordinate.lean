module
public import MCWDClassification.AnnularLeafIdentification
public import MCWDClassification.AnnularJordanLeaves
public import MCWDClassification.ImaginaryCoordinateDescent

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Retain the whole-leaf identification for a fixed descended coordinate.
The same coordinate can then be used for all compact regions. -/
theorem eventually_jordan_leaves_with_descended_coordinate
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
    ∀ᶠ n in atTop, ∀ z ∈ K,
      (D n).leaf ((p n).projection z) =
        levelComponent (u n) ((p n).projection z) ∧
      TauCeti.IsJordanCurve ((D n).leaf ((p n).projection z)) ∧
      ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val.val z ∧
        (p n).projection '' range β = (D n).leaf ((p n).projection z) := by
  have hcompact := eventually_compact_translation_leaves p G hG hlim H Ω hΩ
    φ ψ hφ.continuousOn hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne
    (fun n => u n) hu K hK hr hrR hR hKr
  have hjordan := eventually_jordan_translation_leaves p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne
    (fun n => u n) hu K hK hr hrR hR hKr
  let : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  filter_upwards [hcompact, hjordan] with n hn hj
  intro z hz
  obtain ⟨_, β, hi, h0, h1, heq⟩ := hn z hz
  have hcomp : (p n).projection ''
      levelComponent (fun a => (φ (G n a : ℂ)).im) z =
      levelComponent (u n) ((p n).projection z) := by
    have h := projected_component_eq_of_exhausting_arc
      (p n).projection (p n).holomorphic.continuous
      (fun a => (φ (G n a : ℂ)).im) (u n) (hu n) β β.continuous
      (⟨0, by simp⟩ : Icc (0 : ℝ) 1) (by simpa only [h0] using heq)
    simpa only [h0] using h
  have hleaf : (D n).leaf ((p n).projection z) =
      levelComponent (u n) ((p n).projection z) := (hD n z).trans hcomp
  exact ⟨hleaf, hleaf.symm ▸ hj z hz, β, hi, h0, h1, heq.trans hleaf.symm⟩

end MCWDClassification

