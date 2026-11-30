module
public import MCWDClassification.DeckArcWholeLeaf
public import MCWDClassification.AnnularJoinCoordinateRegion
public import MCWDClassification.AnnularEventualArcs

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Uniform eventual whole-leaf coordinate bijectivity for the actual
covering/limit-map data. The common injective neighbourhood and joining
arcs are constructed from near-identity convergence. -/
theorem eventually_annular_whole_leaf_coordinate_bijective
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
    (K : Set unitDisc) (hK : IsCompact K)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1)
    (hKr : ∀ z ∈ K, (z : ℂ) ∈ ball (0 : ℂ) r) :
    ∀ᶠ n in atTop, ∀ a ∈ K,
      BijOn (fun x => (φ (G n x : ℂ)).re)
        (levelComponent (u n ∘ (p n).projection) a) univ := by
  have hi : InjOn φ (ball (0 : ℂ) 1) := by
    intro x hx y hy heq
    exact (hl x hx).symm.trans ((congrArg ψ heq).trans (hl y hy))
  let T := (r + R) / 2
  have hrT : r < T := by dsimp [T]; linarith
  have hTR : T < R := by dsimp [T]; linarith
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (e n).val.val a ≠ a :=
    hne.mono (fun n hn a => discDeckGroup_fixed_point_free (p n) (e n) hn a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (φ (G n a : ℂ)).im = (φ (G n ((e n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) a)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate G hG hlim
    (fun n => (e n).val) he hfree Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright
    Complex.imCLM.toLinearMap hlevel K hK hr hrT (hTR.trans hR) hKr
  obtain ⟨hU, hregions⟩ := eventually_annular_join_coordinate_region G hG hlim
    (fun n => (e n).val) he φ hi hTR hR
  have hnon := eventually_limit_deck_image_ne_one p G hG hlim e he hne
    (fun n => H.toSubgroup.subtype.comp (Ψ n)) (fun n γ a => hΨ n γ a)
  filter_upwards [harcs, hregions, hnon] with n hn hregion hnn
  intro a ha
  obtain ⟨β, hβ, h0, h1, hb, hlev, hret, hβcoord⟩ := hn a ha
  have hne' : Ψ n (e n) ≠ 1 := fun heq => hnn (congrArg Subtype.val heq)
  have hend : β ⟨1, by simp⟩ = (e n).val.val (β ⟨0, by simp⟩) := by rw [h0, h1]
  have hparam : φ (G n ((e n).val.val a) : ℂ) = φ (G n a : ℂ) +
      (translationParameter φ (Ψ n (e n)).val : ℂ) := by
    rw [hΨ]
    exact translationParameter_spec φ (Ψ n (e n)).val
      (htrans (Ψ n (e n)).val (Ψ n (e n)).property) (G n a)
  have hcoord : ∀ s, φ (G n (β s) : ℂ) = φ (G n a : ℂ) +
      ((s : ℝ) * translationParameter φ (Ψ n (e n)).val : ℝ) := by
    intro s
    rw [hβcoord, hparam, AffineMap.lineMap_apply_module']
    simp [Algebra.smul_def, add_comm]
  have hbij := intertwined_deck_arc_whole_leaf_bijective (p n) (G n) (hG n).continuous
    H φ hφ hi htrans (Ψ n) (hΨ n) (e n) hne' β hend (φ (G n a : ℂ)) hcoord
    {x : unitDisc | ‖(x : ℂ)‖ < R} hU hregion.1
    (fun s => (hregion.2 (β s) (hb s)).1)
    (fun s => (hregion.2 (β s) (hb s)).2)
  have hfun : (fun x : unitDisc => (φ (G n x : ℂ)).im) = u n ∘ (p n).projection :=
    funext (fun x => (hu n x).symm)
  simpa only [h0, hfun] using hbij

end MCWDClassification
