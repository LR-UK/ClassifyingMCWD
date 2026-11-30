module
public import MCWDClassification.AnnularEventualArcs
public import MCWDClassification.AnalyticIntervalCoordinateArc
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The joining arcs constructed in original lines 912--915 are analytic
within their closed parameter interval, uniformly eventually on compact sets. -/
theorem eventually_analytic_annular_coordinate_arcs
    (G : ℕ → unitDisc → unitDisc)
    (hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hG : TendstoLocallyUniformly G id atTop)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (hfree : ∀ᶠ n in atTop, ∀ z : unitDisc, (e n).val z ≠ z)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ)
    (hlevel : ∀ᶠ n in atTop, ∀ z : unitDisc,
      ℓ (φ (G n z : ℂ)) = ℓ (φ (G n ((e n).val z) : ℂ)))
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ z ∈ K,
      ∃ β : C(Icc (0 : ℝ) 1, unitDisc), Injective β ∧
        β ⟨0, by simp⟩ = z ∧ β ⟨1, by simp⟩ = (e n).val z ∧
        (∀ t, ‖(β t : ℂ)‖ ≤ R) ∧
        (∀ t, ℓ (φ (G n (β t) : ℂ)) = ℓ (φ (G n z : ℂ))) ∧
        (e n).val z ∈ levelComponent (fun a => ℓ (φ (G n a : ℂ))) z ∧
        (∀ t, φ (G n (β t) : ℂ) =
          AffineMap.lineMap (φ (G n z : ℂ)) (φ (G n ((e n).val z) : ℂ)) (t : ℝ)) ∧
        AnalyticOn ℝ (fun s => (β (projIcc 0 1 (by norm_num) s) : ℂ))
          (Icc (0 : ℝ) 1) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun u => (G n u : ℂ))
  have hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1) := fun n =>
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (hhol n))
  have ht : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
    apply ((locallyUniform_disc_iff_planeExtension G id).mp hG).congr_right
    intro x hx
    exact planeExtension_coe (fun u : unitDisc => (u : ℂ)) ⟨x, hx⟩
  have hm : ∀ n, MapsTo (g n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro n x hx
    have heq : g n x = (G n ⟨x, hx⟩ : ℂ) :=
      planeExtension_coe (fun u => (G n u : ℂ)) ⟨x, hx⟩
    rw [heq]
    exact (G n ⟨x, hx⟩).property
  have hiφ : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    calc a = ψ (φ a) := (hl a ha).symm
         _ = ψ (φ b) := congrArg ψ hab
         _ = b := hl b hb
  have harcs := eventually_annular_coordinate_arcs_with_coordinate G hhol hG e he hfree
    Ω hΩ φ ψ hφ.continuousOn hψ hmφ hmψ hl hright ℓ hlevel K hK hr hrR hR hKr
  have hreg := eventually_analytic_interval_coordinate_arcs g hg ht hm φ hφ hiφ hR
  filter_upwards [harcs, hreg] with n hn hregular
  intro z hz
  obtain ⟨β, hi, h0, h1, hb, hℓ, hc, hcoord⟩ := hn z hz
  refine ⟨β, hi, h0, h1, hb, hℓ, hc, hcoord, ?_⟩
  let βc : C(Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t => (β t : ℂ), continuous_subtype_val.comp β.continuous⟩
  apply hregular βc (fun t => mem_closedBall_zero_iff.mpr (hb t))
    (φ (G n z : ℂ)) (φ (G n ((e n).val z) : ℂ))
  intro t
  simpa only [βc, g, ContinuousMap.coe_mk, planeExtension_coe] using hcoord t

end MCWDClassification