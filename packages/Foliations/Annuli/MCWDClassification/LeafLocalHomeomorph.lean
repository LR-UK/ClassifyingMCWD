module
public import MCWDClassification.LevelSliceHomeomorph
public import MCWDClassification.ProperLevelLeaves

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An ambient plaque is an open neighbourhood in the leaf subtype when
the ambient neighbourhood is open. This homeomorphism keeps the points fixed. -/
def plaqueSubtypeHomeomorph (L V : Set X) :
    ↥(L ∩ V) ≃ₜ {x : L // (x : X) ∈ V} where
  toFun x := ⟨⟨x, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Homeomorphisms of open leaf plaques, acting by the given map, establish
that the full leaf restriction is a local homeomorphism. -/
theorem isLocalHomeomorph_leafMap_of_plaques
    (L : Set X) (T : Set Y) (f : L → T)
    (h : ∀ x : L, ∃ (V : Set X) (W : Set Y),
      IsOpen V ∧ (x : X) ∈ V ∧ IsOpen W ∧
      ∃ e : ↥(L ∩ V) ≃ₜ ↥(T ∩ W),
        ∀ y, (e y : Y) = (f ⟨y, y.property.1⟩ : Y)) :
    IsLocalHomeomorph f := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨V, W, hV, hx, hW, e, he⟩ := h x
  let V' : Set L := {y | (y : X) ∈ V}
  let W' : Set T := {y | (y : Y) ∈ W}
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hW' : IsOpen W' := hW.preimage continuous_subtype_val
  let E : V' ≃ₜ W' := (plaqueSubtypeHomeomorph L V).symm.trans
    (e.trans (plaqueSubtypeHomeomorph T W))
  refine ⟨V', hV'.mem_nhds hx, ?_⟩
  have hi := hW'.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  have heq : ((Subtype.val : W' → T) ∘ E) = V'.domRestrict f := by
    funext y
    apply Subtype.ext
    exact he ⟨y.val.val, y.val.property, y.property⟩
  rwa [heq] at hi

/-- Connected-fibre neighbourhoods from the regularity argument give a
local homeomorphism of the individual connected level-leaf restriction. -/
theorem isLocalHomeomorph_levelLeafMap_of_connected_fibres
    (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : Continuous f) (hrec : ∀ x, u x = v (f x)) (a : X)
    (hl : ∀ x ∈ levelComponent u a, ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = f ∧ x ∈ e.source ∧
      IsPreconnected ({y | u y = u x} ∩ e.source) ∧
      IsPreconnected ({y | v y = v (f x)} ∩ e.target)) :
    IsLocalHomeomorph (levelLeafMap f u v hf hrec a) := by
  apply isLocalHomeomorph_leafMap_of_plaques
  intro x
  obtain ⟨e, he, hx, hs, ht⟩ := hl x x.property
  have hrec' : ∀ y ∈ e.source, u y = v (e y) := by
    intro y _
    rw [he]
    exact hrec y
  have ht' : IsPreconnected ({y | v y = v (e x)} ∩ e.target) := by
    simpa only [he] using ht
  have hP := exists_level_leaf_plaque_homeomorph e u v hrec' x hx hs ht'
  have huLeaf := levelComponent_eq_of_mem u x.property
  have hvLeaf := levelComponent_eq_of_mem v
    (mapsTo_levelComponent u v f hf hrec a x.property)
  rw [← huLeaf, he, ← hvLeaf] at hP
  obtain ⟨E, hE⟩ := hP
  refine ⟨e.source, e.target, e.open_source, hx, e.open_target, E, ?_⟩
  intro y
  simpa only [levelLeafMap] using hE y

end MCWDClassification
