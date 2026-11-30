module
public import MCWDClassification.LimitLeafMovingPoints
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- Compact pullback inside a specified domain. Keeping the subspace
explicit prevents an ambient connected component from joining points
through the complement of the domain. -/
theorem mem_subdomain_levelComponent_of_compact_pullback
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (D : Set X) (f : X → Y) (u : Y → Z)
    {K : Set X} (hK : IsCompact K) (hKD : K ⊆ D)
    (hf : ContinuousOn f K) (hi : InjOn f K)
    {C : Set Y} (hC : IsPreconnected C) (hCK : C ⊆ f '' K)
    (x y : D) (hx : (x : X) ∈ K) (hy : (y : X) ∈ K)
    (hfx : f x ∈ C) (hfy : f y ∈ C)
    (hu : ∀ a ∈ C, u a = u (f x)) :
    y ∈ levelComponent (fun z : D => u (f z)) x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun a => f a
  have hF : Continuous F := hf.domRestrict
  have hFi : Function.Injective F := by
    intro a b hab
    exact Subtype.ext (hi a.property b.property hab)
  have hCr : C ⊆ range F := by
    rintro a ha
    obtain ⟨b, hb, hba⟩ := hCK ha
    exact ⟨⟨b, hb⟩, hba⟩
  have hpre := hC.preimage_of_isClosedMap hFi hF.isClosedMap hCr
  let j : K → D := fun a => ⟨a, hKD a.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hconn := hpre.image j hj.continuousOn
  have hx' : x ∈ j '' (F ⁻¹' C) := ⟨⟨x, hx⟩, hfx, rfl⟩
  have hy' : y ∈ j '' (F ⁻¹' C) := ⟨⟨y, hy⟩, hfy, rfl⟩
  apply hconn.subset_connectedComponentIn hx' ?_ hy'
  rintro a ⟨b, hb, rfl⟩
  exact hu (F b) hb

/-- Moving-point leaf pullback in the unit disc itself, using the compact
joining set constructed in translation coordinates. -/
theorem eventually_same_disc_levelComponent_of_compact_limit_piece
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (u : ℂ → ℝ) (C : Set ℂ) (hC : IsCompact C) (hc : IsPreconnected C)
    (hdisc : C ⊆ ball (0 : ℂ) 1)
    (x y : ℕ → unitDisc) (a b : unitDisc)
    (ha : (a : ℂ) ∈ C) (hb : (b : ℂ) ∈ C)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hxa : ∀ᶠ n in atTop, g n (x n) = a)
    (hyb : ∀ᶠ n in atTop, g n (y n) = b)
    (hu : ∀ z ∈ C, u z = u a) :
    ∀ᶠ n in atTop, y n ∈ levelComponent (fun z : unitDisc => u (g n z)) (x n) := by
  obtain ⟨c, hcC, hmax⟩ := hC.exists_isMaxOn ⟨(a : ℂ), ha⟩ continuous_norm.continuousOn
  let r := ‖c‖
  let R := (1 + r) / 2
  have hr : 0 ≤ r := norm_nonneg c
  have hr1 : r < 1 := mem_ball_zero_iff.mp (hdisc hcC)
  have hrR : r < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hCr : C ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr (hmax hz)
  have haR : (a : ℂ) ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((hmax ha).trans_lt hrR)
  have hbR : (b : ℂ) ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((hmax hb).trans_lt hrR)
  have hxR := (continuous_subtype_val.tendsto a |>.comp hx).eventually
    (isOpen_ball.mem_nhds haR)
  have hyR := (continuous_subtype_val.tendsto b |>.comp hy).eventually
    (isOpen_ball.mem_nhds hbR)
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt hR
  filter_upwards [eventually_closedDisc_subset_image_of_locallyUniform_id g hg hlim hr hrR hR,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR,
    hxR, hyR, hxa, hyb] with n hn hi hxn hyn hax hby
  apply mem_subdomain_levelComponent_of_compact_pullback (ball (0 : ℂ) 1) (g n) u
    (isCompact_closedBall (0 : ℂ) R) hsub ((hg n).continuousOn.mono hsub) hi
    hc (hCr.trans hn) (x n) (y n) (ball_subset_closedBall hxn) (ball_subset_closedBall hyn)
  · simpa only [hax] using ha
  · simpa only [hby] using hb
  · simpa only [hax] using hu

/-- Equal limiting translation coordinates give eventual membership in the
same disc leaf. This applies to both coordinate directions. -/
theorem eventually_same_disc_leaf_of_translation_coordinate
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : ℕ → unitDisc) (a b : unitDisc)
    (hφa : φ a ∈ Ω) (hφb : φ b ∈ Ω)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hxa : ∀ᶠ n in atTop, g n (x n) = a)
    (hyb : ∀ᶠ n in atTop, g n (y n) = b)
    (heq : ℓ (φ a) = ℓ (φ b)) :
    ∀ᶠ n in atTop, y n ∈ levelComponent (fun z : unitDisc => ℓ (φ (g n z))) (x n) := by
  obtain ⟨C, hC, hc, hdisc, haC, hbC, hu⟩ :=
    compact_coordinate_leaf_piece Ω hΩ φ ψ hψ hmψ hl hr ℓ a b a.property b.property hφa hφb heq
  exact eventually_same_disc_levelComponent_of_compact_limit_piece g hg hlim
    (ℓ ∘ φ) C hC hc hdisc x y a b haC hbC hx hy hxa hyb hu

end MCWDClassification
