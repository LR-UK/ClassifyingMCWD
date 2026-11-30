module
public import MCWDClassification.CompactArcPullback
public import MCWDClassification.ConvexCoordinateSlices

@[expose] public section
open Set Function
namespace MCWDClassification

/-- A connected set in the image of a compact injective restriction has a
connected inverse image in that restriction. -/
theorem isPreconnected_compact_restricted_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K)
    (S : Set Y) (hS : IsPreconnected S) (hSK : S ⊆ f '' K) :
    IsPreconnected (K ∩ f ⁻¹' S) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun a => f a
  have hF : Continuous F := hf.domRestrict
  have hFi : Injective F := fun a b hab => Subtype.ext (hi a.property b.property hab)
  have he := (hF.isClosedEmbedding hFi).isEmbedding.isInducing
  let T : Set K := {a | F a ∈ S}
  have him : F '' T = S := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hy
      obtain ⟨a, ha, rfl⟩ := hSK hy
      exact ⟨⟨a, ha⟩, hy, rfl⟩
  have hT : IsPreconnected T := he.isPreconnected_image.mp (him.symm ▸ hS)
  have hval : (Subtype.val : K → X) '' T = K ∩ f ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, ha⟩
    · rintro ⟨hx, hs⟩
      exact ⟨⟨x, hx⟩, hs, rfl⟩
  rw [← hval]
  exact hT.image _ continuous_subtype_val.continuousOn

/-- Pull an open convex coordinate region back inside an open part of a
compact injective restriction. All horizontal slices are connected at once,
and the coordinate image of the resulting neighbourhood is exactly S. -/
theorem open_convex_coordinate_pullback
    {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (K V : Set X) (hK : IsCompact K)
    (hf : Continuous f) (hi : InjOn f K)
    (hV : IsOpen V) (hVK : V ⊆ K)
    (S : Set ℂ) (hSo : IsOpen S) (hSc : Convex ℝ S) (hSV : S ⊆ f '' V) :
    IsOpen (V ∩ f ⁻¹' S) ∧ f '' (V ∩ f ⁻¹' S) = S ∧
      ∀ t : ℝ, IsPreconnected ({x | (f x).im = t} ∩ (V ∩ f ⁻¹' S)) := by
  refine ⟨hV.inter (hSo.preimage hf), ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hw
      obtain ⟨x, hx, rfl⟩ := hSV hw
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
  · intro t
    let T : Set ℂ := {w | w.im = t} ∩ S
    have hT : IsPreconnected T := isPreconnected_im_fibre_inter_convex S hSc t
    have hTK : T ⊆ f '' K := fun w hw => (hSV hw.2).elim
      (fun x hx => ⟨x, hVK hx.1, hx.2⟩)
    have hc := isPreconnected_compact_restricted_preimage f K hK hf.continuousOn hi T hT hTK
    have heq : K ∩ f ⁻¹' T = {x | (f x).im = t} ∩ (V ∩ f ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨hxK, hxt, hxS⟩
        obtain ⟨y, hyV, hy⟩ := hSV hxS
        have he : y = x := hi (hVK hyV) hxK hy
        exact ⟨hxt, he ▸ hyV, hxS⟩
      · rintro ⟨hxt, hxV, hxS⟩
        exact ⟨hVK hxV, hxt, hxS⟩
    exact heq ▸ hc

end MCWDClassification
