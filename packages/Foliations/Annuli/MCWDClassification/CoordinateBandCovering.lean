module
public import MCWDClassification.LeafLocalHomeomorph
public import Mathlib.Topology.Covering.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Restrict an ambient local inverse to the preimage of any common
scalar-coordinate subset, including a closed interval. -/
def coordinateSliceHomeomorph
    {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → T) (v : Y → T)
    (hrec : ∀ x ∈ e.source, u x = v (e x)) (I : Set T) :
    ↥(u ⁻¹' I ∩ e.source) ≃ₜ ↥(v ⁻¹' I ∩ e.target) where
  toFun x := ⟨e x, ⟨by
    change v (e x) ∈ I
    rw [← hrec x x.property.2]
    exact x.property.1,
    e.map_source x.property.2⟩⟩
  invFun y := ⟨e.symm y, ⟨by
    change u (e.symm y) ∈ I
    rw [hrec _ (e.map_target y.property.2), e.right_inv y.property.2]
    exact y.property.1, e.map_target y.property.2⟩⟩
  left_inv x := Subtype.ext (e.left_inv x.property.2)
  right_inv y := Subtype.ext (e.right_inv y.property.2)
  continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
    (fun x => x.property.2)).subtype_mk _
  continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun y => y.property.2)).subtype_mk _

/-- Shrink a local inverse simultaneously into prescribed source and
target neighbourhoods, without changing its forward function. -/
theorem exists_local_inverse_in_neighborhoods
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (W : Set X) (V : Set Y) (hW : IsOpen W) (hV : IsOpen V)
    (hxW : x ∈ W) (hxV : e x ∈ V) :
    ∃ E : OpenPartialHomeomorph X Y, x ∈ E.source ∧
      (E : X → Y) = e ∧ E.source ⊆ W ∧ E.target ⊆ V := by
  let U := W ∩ (e.source ∩ e ⁻¹' V)
  have hU : IsOpen U := hW.inter (e.isOpen_inter_preimage hV)
  let E := e.restr U
  have hEs : E.source = e.source ∩ U := e.restr_source' U hU
  refine ⟨E, ?_, rfl, ?_, ?_⟩
  · rw [hEs]
    exact ⟨hx, hxW, hx, hxV⟩
  · intro y hy
    rw [hEs] at hy
    exact hy.2.1
  · intro y hy
    have hs := E.map_target hy
    rw [hEs] at hs
    have hv : E (E.symm y) ∈ V := hs.2.2.2
    rw [E.right_inv hy] at hv
    exact hv

/-- Compatible ambient local inverses give a local homeomorphism of
whole coordinate bands, including their boundary levels. -/
theorem isLocalHomeomorph_coordinate_band_map
    {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (u : X → T) (v : Y → T) (I : Set T)
    (A W : Set X) (B V : Set Y)
    (hA : A = u ⁻¹' I ∩ W) (hB : B = v ⁻¹' I ∩ V)
    (hmap : MapsTo f A B)
    (hl : ∀ x ∈ A, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ (e : X → Y) = f ∧ e.source ⊆ W ∧ e.target ⊆ V)
    (hrec : ∀ x, u x = v (f x)) :
    IsLocalHomeomorph (fun x : A => (⟨f x, hmap x.property⟩ : B)) := by
  apply isLocalHomeomorph_leafMap_of_plaques
  intro x
  obtain ⟨e, hx, he, hs, ht⟩ := hl x x.property
  have hsource : A ∩ e.source = u ⁻¹' I ∩ e.source := by
    rw [hA]
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hs h.2⟩, h.2⟩⟩
  have htarget : B ∩ e.target = v ⁻¹' I ∩ e.target := by
    rw [hB]
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ht h.2⟩, h.2⟩⟩
  let E := (Homeomorph.setCongr hsource).trans
    ((coordinateSliceHomeomorph e u v (fun y hy => by rw [he]; exact hrec y) I).trans
      (Homeomorph.setCongr htarget.symm))
  refine ⟨e.source, e.target, e.open_source, hx, e.open_target, E, ?_⟩
  intro y
  simpa [E, coordinateSliceHomeomorph, Homeomorph.setCongr] using congrFun he (y : X)

/-- Compactness upgrades the whole-band local homeomorphism to a covering.
This statement concerns the entire band, not individual level leaves. -/
theorem isCoveringMap_compact_coordinate_band_map
    {X Y T : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (u : X → T) (v : Y → T) (I : Set T)
    (A W : Set X) (B V : Set Y)
    (hA : A = u ⁻¹' I ∩ W) (hB : B = v ⁻¹' I ∩ V)
    (hcompact : IsCompact A) (hmap : MapsTo f A B)
    (hl : ∀ x ∈ A, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ (e : X → Y) = f ∧ e.source ⊆ W ∧ e.target ⊆ V)
    (hrec : ∀ x, u x = v (f x)) :
    IsCoveringMap (fun x : A => (⟨f x, hmap x.property⟩ : B)) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcompact
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (isLocalHomeomorph_coordinate_band_map f u v I A W B V hA hB hmap hl hrec)

end MCWDClassification
