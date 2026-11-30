module
public import MCWDClassification.JordanSphereExterior
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.JordanFilledTopologicalDisc
public import MCWDClassification.FiniteIndexedClosedFamilyComponents
public import MCWDClassification.ConnectedComponentsClopenCounts

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification

/-- Count the actual complementary sphere components of the specified
bounded Jordan-bordered domain in complex coordinates. The outer closed
region includes infinity; every inner filled disc is a separate component. -/
theorem sphereConnectivity_bounded_jordan_plane_domain
    (e : Plane ≃ₜ ℂ) {U : Set Plane}
    (hU : IsOpen U) (hUc : IsConnected U) (hUk : IsCompact (closure U))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    sphereConnectivity (e '' U) = (s.card : ℕ∞) := by
  classical
  obtain ⟨D, hDs, t, hts, hDt, hst, hCS, hfilled, hcell, _, _, hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hJ hdis hfront
  let I := ↥(t : Set (Set Plane))
  let B : I → Set Plane := fun i => i.val ∪ inside i.val
  let A : Option I → Set (OnePoint ℂ) := fun j => match j with
    | none => sphereComplement (e '' inside D)
    | some i => ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
  have hKi (i : I) : IsClosedTopologicalDisc (e '' B i) :=
    isClosedTopologicalDisc_image_filled_jordan e (hJ i.val (hts i.property))
  have hOuter := sphereComplement_jordan_inside_closed_connected e (hJ D hDs)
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
  have hcellI : U = inside D \ ⋃ i : I, B i := by rw [hBUnion]; exact hcell
  have hUnion : sphereComplement (e '' U) = ⋃ j : Option I, A j := by
    rw [iUnion_option]
    change sphereComplement (e '' U) = sphereComplement (e '' inside D) ∪
      ⋃ i : I, ((↑) : ℂ → OnePoint ℂ) '' (e '' B i)
    rw [hcellI]
    simp only [sphereComplement, image_sdiff e.injective,
      image_sdiff OnePoint.coe_injective, compl_sdiff, image_iUnion, union_comm]
  have hcount := connectedComponents_card_finite_indexed_closed_family A hclosed hconn hpair
  have hIcard : Fintype.card I = t.card := by simp [I]
  calc
    sphereConnectivity (e '' U) = ENat.card (ConnectedComponents ↥(⋃ j : Option I, A j)) :=
      connectedComponents_card_eq_of_homeomorph (Homeomorph.setCongr hUnion)
    _ = ENat.card (Option I) := hcount
    _ = (s.card : ℕ∞) := by
      simp only [ENat.card_eq_coe_fintype_card, Fintype.card_option, hIcard]
      exact_mod_cast hcard.symm

end MCWDClassification
