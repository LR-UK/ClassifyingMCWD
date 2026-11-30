module
public import MCWDClassification.NearIdentityCompactImage
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- Pull a connected piece of a coordinate level back through a map that
is injective on a compact set. The piece need not be the entire level. -/
theorem mem_levelComponent_of_compact_injective_pullback
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (u : Y → Z) {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K)
    {C : Set Y} (hC : IsPreconnected C) (hCK : C ⊆ f '' K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (hfx : f x ∈ C) (hfy : f y ∈ C)
    (hu : ∀ a ∈ C, u a = u (f x)) :
    y ∈ levelComponent (u ∘ f) x := by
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
  have hconn := hpre.image (fun a : K => (a : X)) continuous_subtype_val.continuousOn
  have hx' : x ∈ (Subtype.val : K → X) '' (F ⁻¹' C) := ⟨⟨x, hx⟩, hfx, rfl⟩
  have hy' : y ∈ (Subtype.val : K → X) '' (F ⁻¹' C) := ⟨⟨y, hy⟩, hfy, rfl⟩
  apply hconn.subset_connectedComponentIn hx' ?_ hy'
  rintro a ⟨b, hb, rfl⟩
  exact hu (F b) hb

/-- Uniform connected-leaf pullback for maps approaching the identity.
Every connected piece of a scalar level in the smaller disc can eventually
be pulled back inside the larger compact disc. -/
theorem eventually_levelComponent_of_connected_image_piece
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < 1) :
    ∀ᶠ n in atTop, ∀ (u : ℂ → ℝ) (C : Set ℂ), IsPreconnected C →
      C ⊆ closedBall (0 : ℂ) r → ∀ x ∈ closedBall (0 : ℂ) R,
      ∀ y ∈ closedBall (0 : ℂ) R, g n x ∈ C → g n y ∈ C →
      (∀ a ∈ C, u a = u (g n x)) → y ∈ levelComponent (u ∘ g n) x := by
  filter_upwards [eventually_closedDisc_subset_image_of_locallyUniform_id g hg hlim hr hrR hR,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR] with n hcover hi
  intro u C hC hCr x hx y hy hfx hfy hu
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro a ha
    exact (mem_closedBall.mp ha).trans_lt hR
  exact mem_levelComponent_of_compact_injective_pullback (g n) u
    (isCompact_closedBall (0 : ℂ) R) ((hg n).continuousOn.mono hsub) hi
    hC (hCr.trans hcover) hx hy hfx hfy hu

end MCWDClassification
