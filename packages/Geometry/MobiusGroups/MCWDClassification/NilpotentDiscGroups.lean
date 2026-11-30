module
public import MCWDClassification.ElementaryDiscData
public import MCWDClassification.CommutingDiscBoundaryFixedPoints
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section
open Set Function AreaDeficit.Surfaces
namespace MCWDClassification

/-- A free disc group with a nonidentity central element fixes a boundary
point. Only commutation with this element is needed. -/
theorem discGroup_boundary_fixed_point_of_nontrivial_center
    (K : Subgroup DiscAut)
    (hf : ∀ e : K, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (e : K) (he : e ≠ 1) (hc : e ∈ Subgroup.center K) :
    ∃ a : Circle, ∀ g : K, discAutClosedMap g.val ⟨a, by simp⟩ = (a : ℂ) := by
  obtain ⟨p, hp⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point e.val (hf e he)
  let a : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hp.1⟩
  refine ⟨a, ?_⟩
  intro g
  have hgfix : discAutClosedSelfMap g.val p = p := by
    by_cases hg : g = 1
    · subst g
      exact discAutClosedSelfMap_one p
    · have hcomm : Commute e.val g.val :=
        congrArg (fun k : K => k.val) ((Subgroup.mem_center_iff.mp hc) g).symm
      exact (discBoundaryFixedPoints_subset_of_commute e.val g.val
        (fun h => he (Subtype.ext h)) (hf g hg) hcomm hp).2
  exact congrArg (fun z : ClosedDisc => (z : ℂ)) hgfix

/-- The nilpotent output of a Zassenhaus neighborhood is abelian in a
free discrete disc group. This does not assert existence of that neighborhood. -/
theorem discrete_free_nilpotent_discGroup_commute
    (K : Subgroup DiscAut) [DiscreteTopology K] [Group.IsNilpotent K]
    (hf : ∀ e : K, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z) :
    ∀ e f : K, Commute e.val f.val := by
  classical
  rcases subsingleton_or_nontrivial K with htriv | hnontriv
  · let : Subsingleton K := htriv
    intro e f
    have he : e = 1 := Subsingleton.elim _ _
    have hf : f = 1 := Subsingleton.elim _ _
    rw [he, hf]
  · let : Nontrivial K := hnontriv
    have hex : ∃ e : K, e ∈ Subgroup.center K ∧ e ≠ 1 := by
      by_contra h
      push Not at h
      apply Group.IsNilpotent.center_ne_bot K
      exact le_antisymm (fun e he => h e he) bot_le
    obtain ⟨e, hec, he⟩ := hex
    obtain ⟨a, ha⟩ := discGroup_boundary_fixed_point_of_nontrivial_center K hf e he hec
    exact discrete_discGroup_commute_of_boundary_fixed_point K a ha

end MCWDClassification
