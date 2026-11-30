module
public import MCWDClassification.BoundarySingletonCommutation
public import MCWDClassification.FuchsianRepresentationImages

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Explicit geometric alternatives for an elementary disc group: a common
interior fixed point, a common boundary fixed point, or a preserved boundary
pair. The connection from a preserved geodesic to its endpoints is separate. -/
def DiscElementaryData (H : Subgroup DiscAut) : Prop :=
  (∃ z : unitDisc, ∀ e : H, e.val.val z = z) ∨
  (∃ a : Circle, ∀ e : H, discAutClosedMap e.val ⟨a, by simp⟩ = (a : ℂ)) ∨
  ∃ a b : Circle, a ≠ b ∧ ∀ e : H,
    MapsTo (discAutClosedSelfMap e.val)
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩}
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩}

/-- Each explicit elementary alternative gives commutation for a discrete
free disc action. The interior-fixed-point alternative makes the group trivial. -/
theorem discrete_free_elementaryData_commute (H : Subgroup DiscAut)
    [DiscreteTopology H]
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (he : DiscElementaryData H) : ∀ e f : H, Commute e.val f.val := by
  rcases he with ⟨z, hz⟩ | ⟨a, ha⟩ | ⟨a, b, hab, hp⟩
  · have hone : ∀ e : H, e = 1 := by
      intro e
      by_contra hn
      exact hf e hn z (hz e)
    intro e f
    rw [hone e, hone f]
  · exact discrete_discGroup_commute_of_boundary_fixed_point H a ha
  · apply discGroup_commute_of_preserved_boundary_pair H hf a ⟨b, by simp⟩ _ hp
    intro h
    exact hab (Subtype.ext h.symm)

/-- Subgroups of the Fuchsian containers inherit free action, so the explicit
geometric alternatives suffice for their commutativity. -/
theorem fuchsian_subgroup_elementaryData_commute
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (K : Subgroup DiscAut) (hKH : K ≤ H.toSubgroup) (he : DiscElementaryData K) :
    ∀ e f : K, Commute e.val f.val := by
  let : DiscreteTopology K := discreteTopology_subgroup_of_le hKH hH.1
  apply discrete_free_elementaryData_commute K _ he
  intro e hn z
  let eH : H := ⟨e.val, hKH e.property⟩
  have hnH : eH ≠ 1 := by
    intro h
    apply hn
    exact Subtype.ext (congrArg (fun x : H => x.val) h)
  exact fuchsian_fixed_point_free H hH eH hnH z

/-- The elementary geometric cases apply to the finite-generator image groups
used in the alternative-source reduction, with no closure assumption on the image. -/
theorem fuchsian_representation_elementaryData_commute {A : Type*} [Group A]
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup)
    (he : DiscElementaryData ρ.range) : ∀ u v : A, Commute (ρ u) (ρ v) := by
  intro u v
  exact fuchsian_subgroup_elementaryData_commute H hH ρ.range hρ he
    ⟨ρ u, ⟨u, rfl⟩⟩ ⟨ρ v, ⟨v, rfl⟩⟩

end MCWDClassification
