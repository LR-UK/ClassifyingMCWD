module
public import MCWDClassification.MeromorphicFatouComponents
public import MCWDClassification.NormalityOpenDescent

@[expose] public section
open Set Function
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Forward normality on the image of a Fatou neighbourhood follows by
shifting the iterate sequence and descending through its open restriction.
The open-map hypothesis is explicit; deriving it from nonconstancy of the
meromorphic map is a separate analytic step. -/
theorem mem_fatouSet_image_of_open_neighborhood
    (f : PlaneMeromorphicMap) {U : Set ℂ} {z : ℂ}
    (hz : z ∈ U) (hvalid : U ⊆ f.validOrbitSet)
    (hnormal : ComplexDynamics.IsNormalSequenceOn
      (ComplexDynamics.sphericalIterate f.representative) U)
    (hopen : IsOpenMap (fun x : U => f.representative x)) :
    f.representative z ∈ f.fatouSet := by
  have hpull : ComplexDynamics.IsNormalSequenceOn
      (fun n x => ComplexDynamics.sphericalIterate f.representative n
        (f.representative x)) U := by
    intro φ hφ
    obtain ⟨ψ, hψ, g, hg⟩ := hnormal (fun n => φ n + 1)
      (fun a b hab => Nat.add_lt_add_right (hφ hab) 1)
    refine ⟨ψ, hψ, g, ?_⟩
    simpa only [ComplexDynamics.sphericalIterate, Function.iterate_succ_apply] using hg
  have hdown := MCWDClassification.normalSequenceOn_image_of_open
    f.representative U hopen (ComplexDynamics.sphericalIterate f.representative) hpull
  have hU : IsOpen (f.representative '' U) := by
    have heq : (fun x : U => f.representative x) '' univ = f.representative '' U := by
      ext w
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨x, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    exact heq ▸ hopen univ isOpen_univ
  refine ⟨f.representative '' U, hU, ⟨z, hz, rfl⟩, ?_, hdown⟩
  rintro w ⟨x, hx, rfl⟩
  exact f.iterate_mem_validOrbitSet (hvalid hx) 1

end WanderingDynamics.PlaneMeromorphicMap
