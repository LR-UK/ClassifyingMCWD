module
public import MCWDClassification.RegularLeafPlaques
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Restrict a local coordinate homeomorphism respecting levels to its full
source and target level slices. This is local and makes no global image claim. -/
def levelSliceHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → ℝ) (v : Y → ℝ)
    (hrec : ∀ x ∈ e.source, u x = v (e x)) (t : ℝ) :
    ↥({x | u x = t} ∩ e.source) ≃ₜ ↥({y | v y = t} ∩ e.target) where
  toFun x := ⟨e x, ⟨(hrec x x.property.2).symm.trans x.property.1,
    e.map_source x.property.2⟩⟩
  invFun y := ⟨e.symm y, ⟨by
    change u (e.symm y) = t
    rw [hrec _ (e.map_target y.property.2), e.right_inv y.property.2]
    exact y.property.1, e.map_target y.property.2⟩⟩
  left_inv x := Subtype.ext (e.left_inv x.property.2)
  right_inv y := Subtype.ext (e.right_inv y.property.2)
  continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
    (fun x => x.property.2)).subtype_mk _
  continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun y => y.property.2)).subtype_mk _

/--Source: source/MCWD.pdf.                  
                                                                         
                                                           -/
theorem exists_level_leaf_plaque_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → ℝ) (v : Y → ℝ)
    (hrec : ∀ x ∈ e.source, u x = v (e x)) (a : X) (ha : a ∈ e.source)
    (hs : IsPreconnected ({x | u x = u a} ∩ e.source))
    (ht : IsPreconnected ({y | v y = v (e a)} ∩ e.target)) :
    ∃ h : ↥(levelComponent u a ∩ e.source) ≃ₜ
        ↥(levelComponent v (e a) ∩ e.target),
      ∀ x, (h x : Y) = e x := by
  have hsource := levelComponent_inter_eq_connected_fibre u e.source a ha hs
  have htarget : levelComponent v (e a) ∩ e.target =
      {y | v y = u a} ∩ e.target := by
    rw [levelComponent_inter_eq_connected_fibre v e.target (e a) (e.map_source ha) ht,
      hrec a ha]
  let h := (Homeomorph.setCongr hsource).trans
    ((levelSliceHomeomorph e u v hrec (u a)).trans (Homeomorph.setCongr htarget.symm))
  refine ⟨h, ?_⟩
  intro x
  simp [h, levelSliceHomeomorph, Homeomorph.setCongr]

end MCWDClassification
