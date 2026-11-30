module
public import MCWDClassification.AnnularCoordinateInteriorContainment
public import MCWDClassification.AnnularProjectedWholeLeaves
public import MCWDClassification.AnnularEventualArcs

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The entire projected leaf through every point of the compact seed lies
in the common coordinate neighbourhood, eventually. The radius of the joining
arcs is chosen strictly smaller than the neighbourhood radius. -/
theorem eventually_whole_leaves_in_coordinate_neighborhood
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω S : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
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
    (K : Set unitDisc) (hK : IsCompact K)
    (hKS : ∀ a ∈ K, φ (a : ℂ) ∈ interior S)
    {R : ℝ} (hR : R < 1) (hKR : ∀ a ∈ K, ‖(a : ℂ)‖ < R) :
    ∀ᶠ n in atTop, ∀ a ∈ K,
      levelComponent (u n) ((p n).projection a) ⊆
        (p n).projection '' ({a : unitDisc | ‖(a : ℂ)‖ < R} ∩
          (fun a : unitDisc => φ (G n a : ℂ)) ⁻¹' interior S) := by
  by_cases hnon : K.Nonempty
  swap
  · exact Eventually.of_forall (fun n a ha => (hnon ⟨a, ha⟩).elim)
  obtain ⟨a₀, ha₀, hmax⟩ := hK.exists_isMaxOn hnon
    (continuous_subtype_val.norm.continuousOn)
  let r := (‖(a₀ : ℂ)‖ + R) / 2
  let T := (r + R) / 2
  have har : ‖(a₀ : ℂ)‖ < r := by dsimp [r]; linarith [hKR a₀ ha₀]
  have hrR : r < R := by dsimp [r]; linarith [hKR a₀ ha₀]
  have hr : 0 ≤ r := (norm_nonneg _).trans har.le
  have hrT : r < T := by dsimp [T]; linarith
  have hTR : T < R := by dsimp [T]; linarith
  have hKr : ∀ a ∈ K, (a : ℂ) ∈ ball (0 : ℂ) r :=
    fun a ha => mem_ball_zero_iff.mpr ((hmax ha).trans_lt har)
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    exact (hl a ha).symm.trans ((congrArg ψ hab).trans (hl b hb))
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (e n).val.val a ≠ a :=
    hne.mono (fun n hn a => discDeckGroup_fixed_point_free (p n) (e n) hn a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (φ (G n a : ℂ)).im = (φ (G n ((e n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) a)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate G hG hlim
    (fun n => (e n).val) he hfree Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright
    Complex.imCLM.toLinearMap hlevel K hK hr hrT (hTR.trans hR) hKr
  have hwhole := eventually_projected_deck_arcs_eq_levelComponent p G hG hlim H φ
    hφ hφi htrans Ψ hΨ e he u hu (hTR.trans hR)
  have hc : Continuous (fun a : unitDisc => φ (a : ℂ)) :=
    hφ.comp_continuous continuous_subtype_val (fun a => a.property)
  have hsegments := eventually_annular_coordinate_segments_in_interior G hlim
    (fun n => (e n).val) he Ω S hΩ (fun a : unitDisc => φ (a : ℂ)) hc
    (fun a => hmφ a.property) K hK hKS
  filter_upwards [harcs, hwhole, hsegments] with n hn hw hs
  intro a ha
  obtain ⟨β, hi, h0, h1, hb, hlev, _, hcoord⟩ := hn a ha
  apply projected_arc_subset_coordinate_neighborhood (p n).projection
    (fun a : unitDisc => φ (G n a : ℂ)) β
    {a : unitDisc | ‖(a : ℂ)‖ < R}
    (levelComponent (u n) ((p n).projection a)) (interior S)
  · exact fun t => (hb t).trans_lt hTR
  · intro t
    rw [hcoord t]
    exact hs a ha (lineMap_mem_segment ℝ _ _ t.property)
  · exact (hw a β hi h0 h1 hb hlev).symm

end MCWDClassification
