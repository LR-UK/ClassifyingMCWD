module
public import MCWDClassification.CommutingGroupFixedSets
public import MCWDClassification.NilpotentDiscGroups
public import MCWDClassification.FuchsianConjugateStages

@[expose] public section
open Set AreaDeficit.Surfaces
namespace MCWDClassification

/-- The fixed set of a nontrivial nilpotent subgroup inside a torsion-free
Fuchsian group is determined by any one of its nonidentity elements. -/
theorem fuchsian_nilpotent_subgroup_fixedSet_eq
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (K : Subgroup DiscAut) (hKH : K ≤ H.toSubgroup) [Group.IsNilpotent K]
    (g : DiscAut) (hg : g ∈ K) (hne : g ≠ 1) :
    discGroupClosedFixedSet K = discBoundaryFixedPoints g := by
  let : DiscreteTopology K := discreteTopology_subgroup_of_le hKH hH.1
  have hf : ∀ e : K, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z := by
    intro e he z
    let eH : H := ⟨e.val, hKH e.property⟩
    have hnH : eH ≠ 1 := by
      intro h
      exact he (Subtype.ext (congrArg (fun a : H => a.val) h))
    exact fuchsian_fixed_point_free H hH eH hnH z
  exact commuting_free_discGroup_fixedSet_eq K hf
    (discrete_free_nilpotent_discGroup_commute K hf) ⟨g, hg⟩
    (fun h => hne (congrArg (fun a : K => a.val) h))

/-- Whenever a conjugate-stage image is nilpotent, its fixed set is the
boundary fixed set of the distinguished image. The neighborhood theorem
which would supply nilpotency remains an external proof obligation. -/
theorem nilpotent_conjugateStage_fixedSet_eq
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (hw : ρ w ≠ 1)
    (n : ℕ)
    (hn : Group.IsNilpotent ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ)) :
    discGroupClosedFixedSet ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ) =
      discBoundaryFixedPoints (ρ w) := by
  let := hn
  apply fuchsian_nilpotent_subgroup_fixedSet_eq H hH _ _ (ρ w)
    (conjugateStage_image_self_mem S w ρ n) hw
  rintro x ⟨a, ha, rfl⟩
  exact hρ ⟨a, rfl⟩

end MCWDClassification
