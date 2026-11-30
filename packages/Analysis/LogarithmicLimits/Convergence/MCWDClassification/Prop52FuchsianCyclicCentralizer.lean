module
public import MCWDClassification.FullCoordinateTranslations
public import MCWDClassification.TranslationDeckGroups
public import MCWDClassification.BoundarySingletonCommutation
public import MCWDClassification.CommutingDiscBoundaryFixedPoints
public import MCWDClassification.FuchsianRepresentationImages

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The existing coordinate/full-translation and discrete real-subgroup
APIs apply to a discrete coordinate subgroup without assuming fullness. -/
theorem prop52_discrete_coordinate_group_isCyclic
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H] (Ω : Set ℂ)
    (h : HasConformalTranslationCoordinates H.toSubgroup Ω)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w+(t : ℂ) ∈ Ω) : IsCyclic H := by
  obtain ⟨φ,ψ,hφ,hψ,hmφ,hmψ,hl,hr,hg⟩ := h
  let J := coordinateTranslationClosedSubgroup φ hφ.continuousOn
  have hJ := coordinateTranslationClosedSubgroup_full Ω φ ψ hφ hψ hmφ hmψ hl hr ht
  exact discrete_subgroup_isCyclic_of_le_translation_group J Ω hJ H.toSubgroup
    (fun g hmem => hg ⟨g,hmem⟩)

/-- The centralizer of any nonidentity element of a torsion-free Fuchsian
group is cyclic, by the ALREADY checked common-fixed-point and translation
classification. The displayed carrier keeps the subgroup explicit. -/
theorem prop52_fuchsian_centralizer_cyclic
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (γ : H) (hγ : γ ≠ 1) :
    ∃ K : ClosedSubgroup DiscAut,
      (K : Set DiscAut) = {g | g ∈ H ∧ Commute γ.val g} ∧ IsCyclic K := by
  let K : ClosedSubgroup DiscAut :=
    { toSubgroup :=
        { carrier := {g | g ∈ H ∧ Commute γ.val g}
          one_mem' := ⟨H.one_mem,Commute.one_right _⟩
          mul_mem' := fun he hf => ⟨H.mul_mem he.1 hf.1,he.2.mul_right hf.2⟩
          inv_mem' := fun he => ⟨H.inv_mem he.1,he.2.inv_right⟩ }
      isClosed' := H.isClosed'.inter (isClosed_eq
        (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) }
  have hKH : K.toSubgroup ≤ H.toSubgroup := fun _ hg => hg.1
  let : DiscreteTopology K := discreteTopology_subgroup_of_le hKH hH.1
  have hγne : γ.val ≠ 1 := fun h => hγ (Subtype.ext h)
  have hγfree := fuchsian_fixed_point_free H hH γ hγ
  obtain ⟨a,ha⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point γ.val hγfree
  let b : Circle := ⟨(a : ℂ),mem_sphere_zero_iff_norm.mpr ha.1⟩
  have hfree (g : K) (hg : g ≠ 1) : ∀ z : unitDisc, g.val.val z ≠ z := by
    exact fuchsian_fixed_point_free H hH ⟨g.val,g.property.1⟩
      (fun h => hg (Subtype.ext (congrArg (fun x : H => (x : DiscAut)) h)))
  have hfix (g : K) : discAutClosedMap g.val ⟨b,by simp⟩ = (b : ℂ) := by
    by_cases hg : g = 1
    · subst g
      change discAutClosedMap 1 ⟨b,by simp⟩ = (b : ℂ)
      exact congrArg (fun z : ClosedDisc => (z : ℂ)) (discAutClosedSelfMap_one ⟨b,by simp⟩)
    · have hh := discBoundaryFixedPoints_subset_of_commute γ.val g.val hγne
        (hfree g hg) g.property.2 ha
      exact congrArg (fun z : ClosedDisc => (z : ℂ)) hh.2
  have hc : ∀ e f : K, Commute e.val f.val :=
    discrete_discGroup_commute_of_boundary_fixed_point K.toSubgroup b hfix
  have hnon : ∃ e : K, e ≠ 1 :=
    ⟨⟨γ.val,γ.property,Commute.refl _⟩,fun h => hγne (congrArg Subtype.val h)⟩
  refine ⟨K,rfl,?_⟩
  rcases commuting_free_group_translation_coordinates K hfree hc hnon with h | h
  · exact prop52_discrete_coordinate_group_isCyclic K translationHalfPlane h
      (fun t w hw => by simpa [translationHalfPlane] using hw)
  · exact prop52_discrete_coordinate_group_isCyclic K (translationStrip Real.pi) h
      (fun t w hw => by simpa [translationStrip] using hw)
end MCWDClassification

