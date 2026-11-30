module
public import MCWDClassification.ClosedDiscAmbientNormalization
public import MCWDClassification.DiscAutomorphismClosedAction
public import MCWDClassification.DiscAutomorphismStandard

@[expose] public section
noncomputable section
open Set Metric Function AreaDeficit.Surfaces
namespace MCWDClassification

/-- An arbitrary interior puncture of an actual closed topological disc can
 be sent to the centre of the unit closed disc by a homeomorphism. -/
theorem IsClosedTopologicalDisc.exists_pointed_unitDisc_homeomorph
    {P : Set ℂ} (hP : IsClosedTopologicalDisc P) {p : ℂ} (hp : p ∈ interior P) :
    ∃ e : P ≃ₜ ClosedDisc, (e ⟨p, interior_subset hp⟩ : ℂ) = 0 := by
  obtain ⟨F, hF⟩ := hP.exists_ambient_normalization
  let e : P ≃ₜ ClosedDisc := (F.image P).trans (Homeomorph.setCongr hF)
  have hFp : F p ∈ ball (0 : ℂ) 1 := by
    have hi : F p ∈ interior (closedBall (0 : ℂ) 1) := by
      rw [← hF, ← F.image_interior]
      exact mem_image_of_mem F hp
    simpa only [interior_closedBall _ (one_ne_zero : (1 : ℝ) ≠ 0)] using hi
  let a : unitDisc := ⟨F p, hFp⟩
  let g := discStandardAut 1 a
  have hga : g.val a = discZero := by
    have hh := discStandardAut_center 1 a
    exact (g.val.apply_symm_apply discZero).symm ▸ congrArg g.val hh.symm
  refine ⟨e.trans (discAutClosedHomeomorph g), ?_⟩
  change (discAutClosedSelfMap g (discIntoClosedDisc a) : ℂ) = 0
  rw [discAutClosedSelfMap_agrees, hga]
  rfl

/-- Pointed normalization restricts to the actual punctured closed discs. -/
theorem IsClosedTopologicalDisc.punctured_homeomorphic_unitDisc
    {P : Set ℂ} (hP : IsClosedTopologicalDisc P) {p : ℂ} (hp : p ∈ interior P) :
    Nonempty (↥(P \ {p}) ≃ₜ ↥(closedBall (0 : ℂ) 1 \ {0})) := by
  obtain ⟨e, he⟩ := hP.exists_pointed_unitDisc_homeomorph hp
  have hz : e ⟨p, interior_subset hp⟩ = (⟨0, by simp⟩ : ClosedDisc) := Subtype.ext he
  refine ⟨{
    toFun := fun x => ⟨e ⟨x, x.property.1⟩, (e ⟨x, x.property.1⟩).property, ?_⟩
    invFun := fun y => ⟨e.symm ⟨y, y.property.1⟩, (e.symm ⟨y, y.property.1⟩).property, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · intro hx
    apply x.property.2
    have hx0 : (e ⟨x, x.property.1⟩ : ℂ) = 0 := hx
    have h := e.injective ((Subtype.ext hx0).trans hz.symm)
    exact congrArg Subtype.val h
  · intro hy
    apply y.property.2
    have h : e.symm ⟨y, y.property.1⟩ = ⟨p, interior_subset hp⟩ := Subtype.ext hy
    have hh := congrArg e h
    rw [e.apply_symm_apply, hz] at hh
    exact congrArg Subtype.val hh
  · intro x
    apply Subtype.ext
    change (e.symm (e ⟨x, x.property.1⟩) : ℂ) = (x : ℂ)
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, x.property.1⟩)
  · intro y
    apply Subtype.ext
    change (e (e.symm ⟨y, y.property.1⟩) : ℂ) = (y : ℂ)
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, y.property.1⟩)
  · exact (continuous_subtype_val.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

end MCWDClassification
