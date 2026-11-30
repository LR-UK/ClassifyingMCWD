module
public import MCWDClassification.FiniteLeafBoundaryComponents
public import TauCeti.Topology.JordanCurve.Basic

@[expose] public section
open Set Function
namespace MCWDClassification

/-- The finite whole-Jordan-leaf boundary description identifies each
actual boundary component as the whole level leaf through its point. -/
theorem jordan_components_of_finite_leaf_boundary
    {X I J : Type*} [TopologicalSpace X] (u : X → ℝ) (hu : Continuous u)
    (A : Set X) (s : Finset I) (t : Finset J) (a : I → X) (b : J → X)
    (hA : A = (⋃ i ∈ s, levelComponent u (a i)) ∪ (⋃ j ∈ t, levelComponent u (b j)))
    (hs : ∀ i ∈ s, TauCeti.IsJordanCurve (levelComponent u (a i)))
    (ht : ∀ j ∈ t, TauCeti.IsJordanCurve (levelComponent u (b j)))
    (x : X) (hx : x ∈ A) :
    connectedComponentIn A x = levelComponent u x ∧
      TauCeti.IsJordanCurve (connectedComponentIn A x) := by
  classical
  let S : Set (Set X) := (fun i => levelComponent u (a i)) '' (s : Set I) ∪
    (fun j => levelComponent u (b j)) '' (t : Set J)
  have hS : S.Finite := (s.finite_toSet.image _).union (t.finite_toSet.image _)
  have hleaf : ∀ L ∈ S, ∃ y, L = levelComponent u y := by
    rintro L (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨a i, rfl⟩
    · exact ⟨b j, rfl⟩
  have hJordan : ∀ L ∈ S, TauCeti.IsJordanCurve L := by
    rintro L (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact hs i hi
    · exact ht j hj
  have hunion : ⋃₀ S = A := by
    rw [hA]
    simp only [S, sUnion_union, sUnion_image, Finset.mem_coe]
  have hxS : x ∈ ⋃₀ S := hunion.symm ▸ hx
  have he := connectedComponentIn_finite_leaf_union u hu S hS hleaf x hxS
  rw [hunion] at he
  refine ⟨he, ?_⟩
  obtain ⟨L, hLS, hxL⟩ := mem_sUnion.mp hxS
  obtain ⟨y, hy⟩ := hleaf L hLS
  have hLx := levelComponent_eq_of_mem u (hy ▸ hxL)
  rw [he, ← hLx, ← hy]
  exact hJordan L hLS

end MCWDClassification
