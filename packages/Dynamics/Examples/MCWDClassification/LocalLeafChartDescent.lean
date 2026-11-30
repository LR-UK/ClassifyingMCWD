module
public import MCWDClassification.RegularLeafPlaques
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A local covering chart identifies matching scalar level slices. -/
def localLevelFibreHomeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → Z) (v : Y → Z) (c : Z)
    (hrel : ∀ x ∈ e.source, v (e x) = u x) :
    ↥({x | u x = c} ∩ e.source) ≃ₜ ↥({y | v y = c} ∩ e.target) where
  toFun x := ⟨e x, (hrel x x.property.2).trans x.property.1, e.map_source x.property.2⟩
  invFun y := ⟨e.symm y, by
    refine ⟨?_, e.map_target y.property.2⟩
    change u (e.symm y) = c
    rw [← hrel (e.symm y) (e.map_target y.property.2), e.right_inv y.property.2]
    exact y.property.1⟩
  left_inv x := Subtype.ext (e.left_inv x.property.2)
  right_inv y := Subtype.ext (e.right_inv y.property.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => y.property.2)

theorem local_homeomorph_image_level_slice
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → Z) (v : Y → Z) (c : Z)
    (hrel : ∀ x ∈ e.source, v (e x) = u x) :
    e '' ({x | u x = c} ∩ e.source) = {y | v y = c} ∩ e.target := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨(hrel x hxs).trans hx, e.map_source hxs⟩
  · rintro ⟨hy, hyt⟩
    refine ⟨e.symm y, ⟨?_, e.map_target hyt⟩, e.right_inv hyt⟩
    change u (e.symm y) = c
    rw [← hrel (e.symm y) (e.map_target hyt), e.right_inv hyt]
    exact hy

/--Source: source/MCWD.pdf.                     
                                                                         
                                                                 -/
def localLevelComponentHomeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → Z) (v : Y → Z) (x : X)
    (hx : x ∈ e.source) (hrel : ∀ a ∈ e.source, v (e a) = u a)
    (hc : IsPreconnected ({a | u a = u x} ∩ e.source)) :
    ↥(levelComponent u x ∩ e.source) ≃ₜ ↥(levelComponent v (e x) ∩ e.target) := by
  have hsource := levelComponent_inter_eq_connected_fibre u e.source x hx hc
  have ht : IsPreconnected ({b | v b = v (e x)} ∩ e.target) := by
    rw [hrel x hx, ← local_homeomorph_image_level_slice e u v (u x) hrel]
    exact hc.image e (e.continuousOn.mono inter_subset_right)
  have htarget := levelComponent_inter_eq_connected_fibre v e.target (e x) (e.map_source hx) ht
  have heq : {b | v b = u x} ∩ e.target = levelComponent v (e x) ∩ e.target := by
    rw [htarget, hrel x hx]
  exact (Homeomorph.setCongr hsource).trans
    ((localLevelFibreHomeomorph e u v (u x) hrel).trans (Homeomorph.setCongr heq))

end MCWDClassification
