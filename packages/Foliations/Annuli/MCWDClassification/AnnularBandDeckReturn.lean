module
public import MCWDClassification.DeckReturnAndShift
public import MCWDClassification.AnnularCoordinateNeighborhoods
public import MCWDClassification.AnnularWholeLeafCoordinates
public import MCWDClassification.LiftedBandCoordinateInjectivity

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual coordinate neighbourhoods and whole-leaf bijections supply
an injective coordinate on their entire lifted-leaf union, whose image is
exactly the horizontal band of heights attained in the model region. -/
theorem exists_annular_lifted_band_coordinates_with_deck_return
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
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n ⊆ {a : unitDisc | ‖(a : ℂ)‖ < R}) ∧ ∀ᶠ n in atTop,
      IsOpen (V n) ∧ (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
      InjOn (fun x => φ (G n x : ℂ))
        (⋃ a ∈ V n, levelComponent (fun x => (φ (G n x : ℂ)).im) a) ∧
      (fun x => φ (G n x : ℂ)) ''
        (⋃ a ∈ V n, levelComponent (fun x => (φ (G n x : ℂ)).im) a) =
        {w : ℂ | w.im ∈ Complex.im '' interior S} ∧
      (∀ a ∈ V n, ∀ k : ℤ, ((e n) ^ k).val.val a ∈
        levelComponent (fun x => (φ (G n x : ℂ)).im) a) := by
  obtain ⟨R, hR0, hR1, hSR, V, hVdef, hV⟩ := exists_annular_coordinate_neighborhoods
    G hG hlim Ω S hS hSc hSΩ φ ψ hφ hψ hmψ hl hright
  let r := (R + 1) / 2
  let T := (r + 1) / 2
  have hRr : R < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrT : r < T := by dsimp [T]; linarith
  have hT1 : T < 1 := by dsimp [T]; linarith
  have hleaves := eventually_annular_whole_leaf_coordinate_bijective p G hG hlim
    H Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu
    {x : unitDisc | ‖(x : ℂ)‖ ≤ R} (isCompact_disc_norm_sublevel R hR1)
    (hR0.le.trans hRr.le) hrT hT1
    (fun x hx => mem_ball_zero_iff.mpr ((show ‖(x : ℂ)‖ ≤ R from hx).trans_lt hRr))
  have hfree : ∀ᶠ n in atTop, ∀ a : unitDisc, (e n).val.val a ≠ a :=
    hne.mono (fun n hn a => discDeckGroup_fixed_point_free (p n) (e n) hn a)
  have hlevel : ∀ᶠ n in atTop, ∀ a : unitDisc,
      (φ (G n a : ℂ)).im = (φ (G n ((e n).val.val a) : ℂ)).im :=
    Eventually.of_forall (fun n a => imaginary_level_eq_of_translation_equivariance
      H φ htrans (G n) (e n).val (Ψ n (e n)) (hΨ n (e n)) a)
  have harcs := eventually_annular_coordinate_arcs_with_coordinate G hG hlim
    (fun n => (e n).val) he hfree Ω hΩ φ ψ hφ hψ hmφ hmψ hl hright
    Complex.imCLM.toLinearMap hlevel
    {x : unitDisc | ‖(x : ℂ)‖ ≤ R} (isCompact_disc_norm_sublevel R hR1)
    (hR0.le.trans hRr.le) hrT hT1
    (fun x hx => mem_ball_zero_iff.mpr ((show ‖(x : ℂ)‖ ≤ R from hx).trans_lt hRr))
  refine ⟨R, hR0, hR1, V, ?_, ?_⟩
  · intro n a ha
    rw [hVdef n] at ha
    exact ha.1
  filter_upwards [hV, hleaves, harcs] with n hn hlv harc
  let q : unitDisc → ℂ := fun x => φ (G n x : ℂ)
  have hfun : (fun x : unitDisc => (q x).im) = u n ∘ (p n).projection :=
    funext (fun x => (hu n x).symm)
  have hbij : ∀ a ∈ V n, BijOn (fun x => (q x).re)
      (levelComponent (fun x => (q x).im) a) univ := by
    intro a ha
    have hb : ‖(a : ℂ)‖ ≤ R := by
      rw [hVdef n] at ha
      exact ha.1.le
    rw [hfun]
    exact hlv a hb
  refine ⟨hn.1, hn.2.1, injOn_coordinate_level_saturation q (V n) hn.2.2 ?_, ?_, ?_⟩
  · intro a ha x hx y hy heq
    exact (hbij a ha).injOn hx hy (congrArg Complex.re heq)
  · rw [image_coordinate_level_saturation q (V n) (fun a ha => (hbij a ha).surjOn)]
    have him : (fun x => (q x).im) '' V n = Complex.im '' interior S := by
      rw [← hn.2.1, image_image]
    rw [him]

  · intro a ha k
    have hb : ‖(a : ℂ)‖ ≤ R := by
      rw [hVdef n] at ha
      exact ha.1.le
    obtain ⟨β, _, _, _, _, _, hret, _⟩ := harc a hb
    change (e n).val.val a ∈ levelComponent (fun x => (q x).im) a at hret
    rw [hfun] at hret ⊢
    exact deck_zpow_mem_lifted_leaf_of_return (p n) (u n) a (e n) hret k

end MCWDClassification
