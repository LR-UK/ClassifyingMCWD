module
public import MCWDClassification.AnnularCoordinateRegularity
public import MCWDClassification.AnnularWholeLeafContainment
public import MCWDClassification.AnnularCoordinateNeighborhoods
public import MCWDClassification.CoverSaturationBoundary

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A common open surface neighbourhood contains the whole seed leaves,
has connected level slices, and is regular everywhere for the descended
harmonic coordinate. Regularity follows from near-identity disc derivatives. -/
theorem exists_surface_annular_regular_neighborhoods
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω S : Set ℂ) (hΩ : Convex ℝ Ω)
    (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (φ ψ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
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
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (K : Set unitDisc) (hK : IsCompact K)
    (hKS : ∀ a ∈ K, φ (a : ℂ) ∈ interior S) :
    ∃ W : ∀ n, Set (M n), ∀ᶠ n in atTop,
      IsOpen (W n) ∧
      (∀ a ∈ K, levelComponent (u n) ((p n).projection a) ⊆ W n) ∧
      (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W n)) ∧
      ∀ x ∈ W n,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨R, _, hR, hSR, V, hV, hneigh⟩ := exists_annular_coordinate_neighborhoods
    G hG hlim Ω S hS hSc hSΩ φ ψ hφ.continuousOn hψ hmψ hl hright
  have hKR : ∀ a ∈ K, ‖(a : ℂ)‖ < R := by
    intro a ha
    have hm := hSR (mem_image_of_mem ψ (interior_subset (hKS a ha)))
    rw [hl a a.property] at hm
    exact mem_ball_zero_iff.mp hm
  have hwhole := eventually_whole_leaves_in_coordinate_neighborhood p G hG hlim
    H Ω S hΩ φ ψ hφ.continuousOn hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu K hK hKS hR hKR
  have hi : InjOn φ (ball (0 : ℂ) 1) := by
    intro x hx y hy hxy
    exact (hl x hx).symm.trans ((congrArg ψ hxy).trans (hl y hy))
  have hregular := eventually_projected_disc_coordinate_regular p G hG hlim φ hφ hi u hu hh hR
  refine ⟨fun n => (p n).projection '' V n, ?_⟩
  filter_upwards [hneigh, hwhole, hregular] with n hn hw hreg
  refine ⟨(p n).isOpenMap _ hn.1, ?_, ?_, ?_⟩
  · intro a ha
    rw [hV n]
    exact hw a ha
  · intro t
    exact isPreconnected_descended_fibre_inter_image (p n).projection
      (p n).holomorphic.continuous (fun a : unitDisc => (φ (G n a : ℂ)).im)
      (u n) (hu n) (V n) t (hn.2.2 t)
  · rintro x ⟨a, ha, rfl⟩
    rw [hV n] at ha
    have haR : ‖(a : ℂ)‖ < R := ha.1
    have haC : a ∈ {a : unitDisc | ‖(a : ℂ)‖ ≤ R} := haR.le
    exact hreg _ ⟨a, haC, rfl⟩

end MCWDClassification
