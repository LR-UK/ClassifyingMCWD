module
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- The connected component of a level set containing x. This topological
definition alone does not assert an analytic singular-foliation structure. -/
def levelComponent {X Y : Type*} [TopologicalSpace X] (u : X → Y) (x : X) : Set X :=
  connectedComponentIn {y | u y = u x} x

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[simp] theorem mem_levelComponent (u : X → Z) (x : X) : x ∈ levelComponent u x :=
  mem_connectedComponentIn rfl

theorem levelComponent_subset (u : X → Z) (x : X) :
    levelComponent u x ⊆ {y | u y = u x} := connectedComponentIn_subset _ _

theorem isConnected_levelComponent (u : X → Z) (x : X) :
    IsConnected (levelComponent u x) :=
  ⟨⟨x, mem_levelComponent u x⟩, isPreconnected_connectedComponentIn⟩

theorem levelComponent_eq_of_mem (u : X → Z) {x y : X}
    (hy : y ∈ levelComponent u x) : levelComponent u x = levelComponent u y := by
  have hval := levelComponent_subset u x hy
  have hsets : {z | u z = u x} = {z | u z = u y} := by rw [hval]
  exact (connectedComponentIn_eq hy).trans (congrArg (fun S => connectedComponentIn S y) hsets)

/-- A continuous map respecting the scalar coordinates maps each connected
level component into a connected level component. Equality of images is not
claimed without additional hypotheses. -/
theorem mapsTo_levelComponent (u : X → Z) (v : Y → Z) (f : X → Y)
    (hf : Continuous f) (hrec : ∀ x, u x = v (f x)) (x : X) :
    MapsTo f (levelComponent u x) (levelComponent v (f x)) := by
  intro y hy
  have hi := hf.continuousOn.mapsTo_connectedComponentIn
    (s := {w | u w = u x}) (a := x) (show u x = u x from rfl) hy
  apply connectedComponentIn_mono (f x) (F := f '' {w | u w = u x})
    (G := {w | v w = v (f x)}) ?_ hi
  rintro w ⟨t, ht, rfl⟩
  exact (hrec t).symm.trans (ht.trans (hrec x))

/-- A homeomorphism respecting scalar coordinates maps whole connected
level components onto one another, as needed for deck invariance. -/
theorem image_levelComponent_homeomorph (u : X → Z) (v : Y → Z) (e : X ≃ₜ Y)
    (hrec : ∀ x, u x = v (e x)) (x : X) :
    e '' levelComponent u x = levelComponent v (e x) := by
  apply Subset.antisymm
  · exact (mapsTo_levelComponent u v e e.continuous hrec x).image_subset
  · intro y hy
    have hback : ∀ y, v y = u (e.symm y) := fun y => by
      simpa using (hrec (e.symm y)).symm
    have hm := mapsTo_levelComponent v u e.symm e.symm.continuous hback (e x) hy
    exact ⟨e.symm y, by simpa using hm, e.apply_symm_apply y⟩

end MCWDClassification
