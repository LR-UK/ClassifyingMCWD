module
public import MCWDClassification.CoordinateLeafArcs
public import MCWDClassification.NearIdentityLeafPullback

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                     
                                                                     
                                                                        
                                                         -/
theorem exists_injective_arc_compact_pullback
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (K : Set X) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K)
    (α : C(Icc (0 : ℝ) 1, Y)) (hα : Injective α)
    (himage : range α ⊆ f '' K)
    (x y : X) (hx : x ∈ K) (hy : y ∈ K)
    (hstart : α ⟨0, by simp⟩ = f x) (hend : α ⟨1, by simp⟩ = f y) :
    ∃ β : C(Icc (0 : ℝ) 1, X), Injective β ∧
      β ⟨0, by simp⟩ = x ∧ β ⟨1, by simp⟩ = y ∧
      (∀ t, β t ∈ K) ∧ (∀ t, f (β t) = α t) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun a => f a
  have hF : Continuous F := hf.domRestrict
  have hFi : Injective F := fun a b hab => Subtype.ext (hi a.property b.property hab)
  let E : K ≃ₜ range F := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hmem (t : Icc (0 : ℝ) 1) : α t ∈ range F := by
    obtain ⟨a, ha, he⟩ := himage ⟨t, rfl⟩
    exact ⟨⟨a, ha⟩, he⟩
  let A : C(Icc (0 : ℝ) 1, range F) :=
    ⟨fun t => ⟨α t, hmem t⟩, α.continuous.subtype_mk _⟩
  let β : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun t => (E.symm (A t) : X),
      continuous_subtype_val.comp (E.symm.continuous.comp A.continuous)⟩
  have hβK (t) : β t ∈ K := (E.symm (A t)).property
  have hβf (t) : f (β t) = α t := by
    have he := congrArg Subtype.val (E.apply_symm_apply (A t))
    exact he
  refine ⟨β, ?_, ?_, ?_, hβK, hβf⟩
  · intro t u htu
    apply hα
    rw [← hβf t, ← hβf u, htu]
  · exact hi (hβK _) hx ((hβf _).trans hstart)
  · exact hi (hβK _) hy ((hβf _).trans hend)

end MCWDClassification

