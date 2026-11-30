module
public import MCWDClassification.LevelComponents
public import MCWDClassification.NonconstantAffineLevels

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Any connected piece of one level containing x is contained in the
connected level component at x. -/
theorem subset_levelComponent_of_isPreconnected
    {X Y : Type*} [TopologicalSpace X] (u : X → Y)
    (S : Set X) (hS : IsPreconnected S) {x : X} (hx : x ∈ S)
    (hu : ∀ y ∈ S, u y = u x) : S ⊆ levelComponent u x := by
  exact hS.subset_connectedComponentIn hx (fun y hy => hu y hy)

/-- Constancy on connected leaves gives constancy on every connected
piece of a scalar level. -/
theorem eq_of_same_levelComponent_on_preconnected_set
    {X Y Z : Type*} [TopologicalSpace X] (u : X → Y) (v : X → Z)
    (h : ∀ x y, y ∈ levelComponent u x → v y = v x)
    (S : Set X) (hS : IsPreconnected S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hu : ∀ z ∈ S, u z = u x) : v y = v x :=
  h x y (subset_levelComponent_of_isPreconnected u S hS hx hu hy)

/-- On a neighbourhood with connected restricted fibres, equality of
connected level components supplies the local level implication needed by
the harmonic-factor argument. Connectedness of these fibres remains explicit. -/
theorem local_levels_of_equal_levelComponents
    {X Y Z : Type*} [TopologicalSpace X] (u : X → Y) (v : X → Z)
    (V : Set X) (hfibres : ∀ x ∈ V, IsPreconnected ({y | u y = u x} ∩ V))
    (hleaves : ∀ x, levelComponent u x = levelComponent v x) :
    ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y := by
  intro x hx y hy hxy
  have hm : y ∈ levelComponent u x :=
    subset_levelComponent_of_isPreconnected u _ (hfibres x hx) ⟨rfl, hx⟩
      (fun z hz => hz.1) ⟨hxy.symm, hy⟩
  rw [hleaves x] at hm
  exact (levelComponent_subset v x hm).symm

/-- Nonconstant affine post-composition preserves entire connected leaves,
not just the scalar level relation. -/
theorem levelComponent_eq_of_nonzero_affine
    {X : Type*} [TopologicalSpace X] (u v : X → ℝ)
    (a b : ℝ) (ha : a ≠ 0) (hab : ∀ x, v x = a * u x + b) (x : X) :
    levelComponent u x = levelComponent v x := by
  have he : {y | u y = u x} = {y | v y = v x} := by
    ext y
    exact levels_iff_of_nonzero_affine u v a b ha hab y x
  unfold levelComponent
  rw [he]

end MCWDClassification
