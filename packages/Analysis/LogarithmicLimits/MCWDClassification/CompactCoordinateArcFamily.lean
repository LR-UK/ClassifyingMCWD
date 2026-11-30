module
public import MCWDClassification.CompactArcPullback

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A compact family remains compact when pulled back through a continuous
injective map on a compact region. No continuity of the selected inverse
values is assumed. -/
theorem isCompact_range_compact_pullback
    {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace T] [CompactSpace T]
    (f : X → Y) (K : Set X) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K)
    (α : T → Y) (hα : Continuous α) (β : T → X)
    (hβK : ∀ t, β t ∈ K) (hβf : ∀ t, f (β t) = α t) :
    IsCompact (range β) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun a => f a
  have hF : Continuous F := hf.domRestrict
  have hFi : Injective F := fun a b hab => Subtype.ext (hi a.property b.property hab)
  let E : K ≃ₜ range F := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hmem (t : T) : α t ∈ range F := ⟨⟨β t, hβK t⟩, hβf t⟩
  let A : T → range F := fun t => ⟨α t, hmem t⟩
  have hA : Continuous A := hα.subtype_mk _
  have heq : β = fun t => (E.symm (A t) : X) := by
    funext t
    apply hi (hβK t) (E.symm (A t)).property
    have he := congrArg Subtype.val (E.apply_symm_apply (A t))
    exact (hβf t).trans he.symm
  rw [heq]
  exact isCompact_range (continuous_subtype_val.comp (E.symm.continuous.comp hA))

/-- The paper's coordinate-line formula gives compactness of the union of
joining arcs over a compact set, even when the arcs were selected separately.
This supplies a family statement beyond compactness of each individual arc. -/
theorem isCompact_union_coordinate_arc_ranges
    {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (K S : Set X) (hK : IsCompact K) (hS : IsCompact S)
    (hf : ContinuousOn f K) (hi : InjOn f K) (e : X → X)
    (hstart : ContinuousOn f S) (hend : ContinuousOn (f ∘ e) S)
    (β : S → C(Icc (0 : ℝ) 1, X))
    (hβK : ∀ z t, β z t ∈ K)
    (hcoord : ∀ z t, f (β z t) =
      AffineMap.lineMap (f z) (f (e z)) (t : ℝ)) :
    IsCompact (⋃ z : S, range (β z)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let α : S × Icc (0 : ℝ) 1 → ℂ := fun q =>
    AffineMap.lineMap (f q.1) (f (e q.1)) (q.2 : ℝ)
  have ha : Continuous (fun q : S × Icc (0 : ℝ) 1 => f q.1) :=
    hstart.domRestrict.comp continuous_fst
  have hb : Continuous (fun q : S × Icc (0 : ℝ) 1 => f (e q.1)) :=
    hend.domRestrict.comp continuous_fst
  have ht : Continuous (fun q : S × Icc (0 : ℝ) 1 => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hα : Continuous α := by
    simp only [α, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub ht).smul ha).add (ht.smul hb)
  have hc := isCompact_range_compact_pullback f K hK hf hi α hα
    (fun q : S × Icc (0 : ℝ) 1 => β q.1 q.2)
    (fun q => hβK q.1 q.2) (fun q => hcoord q.1 q.2)
  have heq : range (fun q : S × Icc (0 : ℝ) 1 => β q.1 q.2) =
      ⋃ z : S, range (β z) := by
    ext x
    simp only [mem_range, mem_iUnion, Prod.exists]
  exact heq ▸ hc

end MCWDClassification

