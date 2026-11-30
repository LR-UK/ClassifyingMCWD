module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Schoenflies.Plane

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Open neighbourhood homeomorphisms produce actual ambient partial
charts, retaining the supplied coordinate on their whole source. -/
theorem exists_partial_chart_of_open_region_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} (hW : IsOpen W) {T : Set Y} (hT : IsOpen T)
    (h : ↥W ≃ₜ ↥T) {x : X} (hx : x ∈ W) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧
      ∀ z : ↥W, e z = (h z : Y) := by
  let hWn : Nonempty (↥W) := ⟨⟨x, hx⟩⟩
  let hTn : Nonempty (↥T) := ⟨h ⟨x, hx⟩⟩
  let iW := (⟨W, hW⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hWn
  let iT := (⟨T, hT⟩ : TopologicalSpace.Opens Y).openPartialHomeomorphSubtypeCoe hTn
  let e := iW.symm.trans (h.toOpenPartialHomeomorph.trans iT)
  refine ⟨e, ?_, ?_⟩
  · simp [e, iW, iT, hx]
  · intro z
    have hi : iW.symm (z : X) = z := iW.left_inv (mem_univ z)
    change iT (h (iW.symm (z : X))) = (h z : Y)
    rw [hi]
    rfl

/-- An ambient coordinate describing the actual closed set by one
coordinate inequality supplies a half-space chart on that actual set. -/
theorem exists_halfspace_chart_of_ambient_coordinate
    {S V : Set ℂ} (hV : IsOpen V) (G : ℂ ≃ₜ Schoenflies.Plane)
    (hG : ∀ z ∈ V, z ∈ S ↔ 0 ≤ (G z) 0) {p : ↥S} (hp : (p : ℂ) ∈ V) :
    ∃ e : OpenPartialHomeomorph ↥S (EuclideanHalfSpace 2),
      p ∈ e.source ∧ (e p).val = G p := by
  let W : Set ↥S := {z | (z : ℂ) ∈ V}
  let T : Set (EuclideanHalfSpace 2) := {w | w.val ∈ G '' V}
  have hW : IsOpen W := hV.preimage continuous_subtype_val
  have hT : IsOpen T := (G.isOpenMap V hV).preimage continuous_subtype_val
  have hInvV (w : ↥T) : G.symm w.val.val ∈ V := by
    obtain ⟨z, hz, he⟩ := w.property
    simpa only [← he, G.symm_apply_apply] using hz
  have hInvS (w : ↥T) : G.symm w.val.val ∈ S := by
    apply (hG _ (hInvV w)).mpr
    simpa only [G.apply_symm_apply] using w.val.property
  let h : ↥W ≃ₜ ↥T := {
    toFun := fun z => ⟨⟨G z.val.val, (hG _ z.property).mp z.val.property⟩,
      z.val.val, z.property, rfl⟩
    invFun := fun w => ⟨⟨G.symm w.val.val, hInvS w⟩, hInvV w⟩
    left_inv := fun z => Subtype.ext (Subtype.ext (G.symm_apply_apply z.val.val))
    right_inv := fun w => Subtype.ext (Subtype.ext (G.apply_symm_apply w.val.val))
    continuous_toFun := ((G.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    continuous_invFun := ((G.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  obtain ⟨e, hpe, he⟩ := exists_partial_chart_of_open_region_homeomorph hW hT h hp
  refine ⟨e, hpe, ?_⟩
  exact congrArg (fun w : EuclideanHalfSpace 2 => w.val) (he ⟨p, hp⟩)

end MCWDClassification
