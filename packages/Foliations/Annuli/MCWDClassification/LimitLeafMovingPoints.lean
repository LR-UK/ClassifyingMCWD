module
public import MCWDClassification.NearIdentityLeafPullback
public import MCWDClassification.CoordinateLeafPieces
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The moving-point form of the connected-leaf step at original TEX line
888: a compact connected piece of a limiting coordinate level joins the
fixed images of two convergent lifted orbits. Its inverse joins the orbits
for all sufficiently large times. -/
theorem eventually_same_levelComponent_of_compact_limit_piece
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (u : ℂ → ℝ) (C : Set ℂ) (hC : IsCompact C) (hc : IsPreconnected C)
    (hdisc : C ⊆ ball (0 : ℂ) 1)
    (x y : ℕ → ℂ) (a b : ℂ)
    (ha : a ∈ C) (hb : b ∈ C)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hxa : ∀ᶠ n in atTop, g n (x n) = a)
    (hyb : ∀ᶠ n in atTop, g n (y n) = b)
    (hu : ∀ z ∈ C, u z = u a) :
    ∀ᶠ n in atTop, y n ∈ levelComponent (u ∘ g n) (x n) := by
  obtain ⟨c, hcC, hmax⟩ := hC.exists_isMaxOn ⟨a, ha⟩ continuous_norm.continuousOn
  let r := ‖c‖
  let R := (1 + r) / 2
  have hr : 0 ≤ r := norm_nonneg c
  have hr1 : r < 1 := mem_ball_zero_iff.mp (hdisc hcC)
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hCr : C ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr (hmax hz)
  have haR : a ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((hmax ha).trans_lt hrR)
  have hbR : b ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((hmax hb).trans_lt hrR)
  have hxR := hx.eventually (isOpen_ball.mem_nhds haR)
  have hyR := hy.eventually (isOpen_ball.mem_nhds hbR)
  filter_upwards [eventually_levelComponent_of_connected_image_piece g hg hlim hr hrR hR,
    hxR, hyR, hxa, hyb] with n hn hxn hyn hax hby
  apply hn u C hc hCr (x n) (ball_subset_closedBall hxn)
    (y n) (ball_subset_closedBall hyn)
  · simpa only [hax] using ha
  · simpa only [hby] using hb
  · simpa only [hax] using hu

/-- Equal limiting translation coordinates give eventual membership in the
same connected pulled-back leaf. The compact joining piece is constructed,
not supplied as an additional hypothesis. -/
theorem eventually_same_leaf_of_translation_coordinate
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : ℕ → ℂ) (a b : ℂ)
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hxa : ∀ᶠ n in atTop, g n (x n) = a)
    (hyb : ∀ᶠ n in atTop, g n (y n) = b)
    (heq : ℓ (φ a) = ℓ (φ b)) :
    ∀ᶠ n in atTop, y n ∈ levelComponent (fun z => ℓ (φ (g n z))) (x n) := by
  obtain ⟨C, hC, hc, hdisc, haC, hbC, hu⟩ :=
    compact_coordinate_leaf_piece Ω hΩ φ ψ hψ hmψ hl hr ℓ a b ha hb hφa hφb heq
  exact eventually_same_levelComponent_of_compact_limit_piece g hg hlim
    (ℓ ∘ φ) C hC hc hdisc x y a b haC hbC hx hy hxa hyb hu

end MCWDClassification

