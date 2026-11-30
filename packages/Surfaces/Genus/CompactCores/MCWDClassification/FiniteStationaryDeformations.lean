module
public import MCWDClassification.CoveringPreimageDeformation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- Compose a finite ordered list of parameterized continuous maps,
using the same deformation parameter for every factor. -/
def listDeformation {ι Y : Type*} [TopologicalSpace Y]
    (H : ι → C(unitInterval × Y, Y)) : List ι → C(unitInterval × Y, Y)
  | [] => ⟨Prod.snd, continuous_snd⟩
  | i :: l => ⟨fun q => H i (q.1, listDeformation H l q),
      (H i).continuous.comp (continuous_fst.prodMk (listDeformation H l).continuous)⟩

/-- A finite family of stationary deformations which preserves every
retained set constructs a stationary deformation onto their actual
intersection. No commutativity or preassigned combined deformation is
assumed. -/
theorem exists_finite_stationary_deformation
    {ι Y : Type*} [Finite ι] [TopologicalSpace Y]
    (A : ι → Set Y) (H : ι → C(unitInterval × Y, Y))
    (hzero : ∀ i y, H i (0, y) = y)
    (hone : ∀ i y, H i (1, y) ∈ A i)
    (hpres : ∀ i j t, ∀ y ∈ A j, H i (t, y) ∈ A j)
    (hfix : ∀ i t, ∀ y ∈ A i, H i (t, y) = y) :
    ∃ G : C(unitInterval × Y, Y),
      (∀ y, G (0, y) = y) ∧
      (∀ y, G (1, y) ∈ ⋂ i, A i) ∧
      (∀ t, ∀ y ∈ ⋂ i, A i, G (t, y) = y) := by
  classical
  let := Fintype.ofFinite ι
  have h0 (l : List ι) (y : Y) : listDeformation H l (0, y) = y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change H i (0, listDeformation H l (0, y)) = y
      rw [ih, hzero]
  have h1 (l : List ι) (y : Y) :
      ∀ i ∈ l, listDeformation H l (1, y) ∈ A i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      intro j hj
      change H i (1, listDeformation H l (1, y)) ∈ A j
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hone j _
      · exact hpres i j 1 _ (ih j hj)
  have hf (l : List ι) (t : unitInterval) (y : Y)
      (hy : ∀ i ∈ l, y ∈ A i) : listDeformation H l (t, y) = y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change H i (t, listDeformation H l (t, y)) = y
      rw [ih (fun j hj => hy j (List.mem_cons_of_mem i hj))]
      exact hfix i t y (hy i List.mem_cons_self)
  let l := (Finset.univ : Finset ι).toList
  refine ⟨listDeformation H l, h0 l, ?_, ?_⟩
  · intro y
    exact mem_iInter.mpr (fun i => h1 l y i (Finset.mem_toList.mpr (Finset.mem_univ i)))
  · intro t y hy
    exact hf l t y (fun i _ => mem_iInter.mp hy i)

/-- Lift the finite family to a covering after constructing its
combined stationary deformation. This concerns the full preimage of
the actual intersection. -/
theorem finite_stationary_deformations_covering_preimage
    {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsCoveringMap p)
    (A : ι → Set Y) (H : ι → C(unitInterval × Y, Y))
    (hzero : ∀ i y, H i (0, y) = y)
    (hone : ∀ i y, H i (1, y) ∈ A i)
    (hpres : ∀ i j t, ∀ y ∈ A j, H i (t, y) ∈ A j)
    (hfix : ∀ i t, ∀ y ∈ A i, H i (t, y) = y) :
    isHomotopyEquivInclusion (p ⁻¹' ⋂ i, A i) (univ : Set X) := by
  obtain ⟨G, h0, h1, hf⟩ := exists_finite_stationary_deformation A H hzero hone hpres hfix
  exact covering_preimage_homotopyEquivInclusion_of_deformation p hp _ G h0 h1 hf

#print axioms exists_finite_stationary_deformation
#print axioms finite_stationary_deformations_covering_preimage
end MCWDClassification
