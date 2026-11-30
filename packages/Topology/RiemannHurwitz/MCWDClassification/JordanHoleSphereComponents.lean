module
public import MCWDClassification.JordanDomainSphereComponents
public import MCWDClassification.FiniteIndexedClosedFamilyComponent

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification

/-- Each filled inner Jordan hole is the WHOLE actual complementary sphere
component. This retains the component identity from the existing proof
counting the complementary components. -/
theorem sphere_complement_component_eq_filled_jordan_hole
    (e : Plane ≃ₜ ℂ) {D Ω : Set Plane} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t, TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t, C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t, ∀ E ∈ t, C ≠ E →
      Disjoint (C ∪ inside C) (E ∪ inside E))
    (hcell : Ω = inside D \ ⋃ C ∈ t, C ∪ inside C) :
    ∀ C ∈ t, ∀ p ∈ C ∪ inside C,
      connectedComponentIn (sphereComplement (e '' Ω)) ((e p : ℂ) : OnePoint ℂ) =
        ((↑) : ℂ → OnePoint ℂ) '' (e '' (C ∪ inside C)) := by
  classical
  let I := ↥(t : Set (Set Plane))
  let B : I → Set Plane := fun i => i.val ∪ inside i.val
  let A : Option I → Set (OnePoint ℂ) := fun j => match j with
    | none => sphereComplement (e '' inside D)
    | some i => ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
  have hKi (i : I) : IsClosedTopologicalDisc (e '' B i) :=
    isClosedTopologicalDisc_image_filled_jordan e (hJ i.val i.property)
  have hOuter := sphereComplement_jordan_inside_closed_connected e hD
  have hclosed (j : Option I) : IsClosed (A j) := by
    cases j with
    | none => exact hOuter.1
    | some i => exact ((hKi i).isCompact.image OnePoint.continuous_coe).isClosed
  have hconn (j : Option I) : IsConnected (A j) := by
    cases j with
    | none => exact hOuter.2
    | some i => exact (hKi i).isConnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub (i : I) : A (some i) ⊆ ((↑) : ℂ → OnePoint ℂ) '' (e '' inside D) :=
    image_mono (image_mono (hCS i.val i.property))
  have hOutIn (i : I) : Disjoint (A none) (A (some i)) := by
    apply disjoint_left.mpr
    intro q hq hqi
    exact hq (hsub i hqi)
  have hpair : Pairwise (fun j k => Disjoint (A j) (A k)) := by
    intro j k hjk
    cases j with
    | none =>
      cases k with
      | none => exact False.elim (hjk rfl)
      | some i => exact hOutIn i
    | some i =>
      cases k with
      | none => exact (hOutIn i).symm
      | some j =>
        have hij : i ≠ j := fun h => hjk (congrArg some h)
        apply disjoint_left.mpr
        rintro q ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        have heq : w = z := OnePoint.coe_injective hwz
        subst w
        obtain ⟨a, ha, rfl⟩ := hz
        obtain ⟨b, hb, hba⟩ := hw
        have hbeq : b = a := e.injective hba
        subst b
        exact disjoint_left.mp
          (hfilled i.val i.property j.val j.property (fun h => hij (Subtype.ext h))) ha hb
  have hBUnion : (⋃ i : I, B i) = ⋃ C ∈ t, C ∪ inside C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
    · intro hx
      obtain ⟨C, hCt, hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, hxC⟩
  have hcellI : Ω = inside D \ ⋃ i : I, B i := by rw [hBUnion]; exact hcell
  have hUnion : sphereComplement (e '' Ω) = ⋃ j : Option I, A j := by
    rw [iUnion_option]
    change sphereComplement (e '' Ω) = sphereComplement (e '' inside D) ∪
      ⋃ i : I, ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
    rw [hcellI]
    simp only [sphereComplement, image_sdiff e.injective,
      image_sdiff OnePoint.coe_injective, compl_sdiff, image_iUnion, union_comm]
  intro C hCt p hp
  have hx : ((e p : ℂ) : OnePoint ℂ) ∈ A (some (⟨C, hCt⟩ : I)) :=
    mem_image_of_mem _ (mem_image_of_mem e hp)
  have hc := connectedComponentIn_finite_indexed_closed_family A hclosed
    (fun j => (hconn j).isPreconnected) hpair (some (⟨C, hCt⟩ : I)) hx
  rw [← hUnion] at hc
  exact hc

end MCWDClassification
