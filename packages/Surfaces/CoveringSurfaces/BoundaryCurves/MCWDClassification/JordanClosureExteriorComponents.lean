module
public import MCWDClassification.OpenFamilyComponentRange
public import MCWDClassification.BoundedJordanDomainDecomposition

@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- The complement of the filled Jordan side is its actual open outside.
This identity follows directly from the native bounded-component split. -/
theorem compl_filled_side_eq_outside (D : Set Plane) :
    (D ∪ inside D)ᶜ = outside D := by
  ext x
  constructor
  · intro hx
    have hxD : x ∉ D := fun hh => hx (Or.inl hh)
    have hxI : x ∉ inside D := fun hh => hx (Or.inr hh)
    exact ((inside_union_outside D).symm ▸ hxD : x ∈ inside D ∪ outside D).resolve_left hxI
  · rintro hx (hxD | hxI)
    · exact hx.1 hxD
    · exact disjoint_left.mp disjoint_inside_outside hxI hx

/-- EXACT count of the unchanged physical exterior components, including
the unbounded original outer component, for the same Jordan-bordered
source. Unlike sphereConnectivity this counts actual Plane component sets
outside closure U; the equality is derived from the existing outer/inner
Jordan decomposition. No face-count/Euler assumption is present. -/
theorem jordan_closure_exterior_component_encard
    {U : Set Plane} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (s : Finset (Set Plane))
    (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C) :
    (connectedComponentIn (closure U)ᶜ '' (closure U)ᶜ).encard = (s.card : ℕ∞) := by
  classical
  obtain ⟨D,hDs,t,hts,_,_,hCS,hfilled,_,hcl,_,hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hJ hdis hfront
  let I := ↥(t : Set (Set Plane))
  let A : Option I → Set Plane := fun j => match j with
    | none => outside D
    | some i => inside i.val
  have hDi := jordan_curve_isSeparating (hJ D hDs)
  have hJi (i : I) := jordan_curve_isSeparating (hJ i.val (hts i.property))
  have hopen (j : Option I) : IsOpen (A j) := by
    cases j with
    | none => exact hDi.isOpen_outside
    | some i => exact (hJi i).isOpen_inside
  have hconn (j : Option I) : IsConnected (A j) := by
    cases j with
    | none => exact hDi.isConnected_outside
    | some i => exact (hJi i).isConnected_inside
  have hOutIn (i : I) : Disjoint (A none) (A (some i)) := by
    apply disjoint_left.mpr
    intro x hx hxI
    exact disjoint_left.mp disjoint_inside_outside
      (hCS i.val i.property (Or.inr hxI)) hx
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
        apply (hfilled i.val i.property j.val j.property ?_).mono subset_union_right subset_union_right
        exact fun hh => hjk (congrArg some (Subtype.ext hh))
  have hinsideUnion : (⋃ C ∈ t,inside C) = ⋃ i : I,inside i.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨C,hCt,hxC⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨C,hCt⟩,hxC⟩
    · intro hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val,i.property,hxi⟩
  have hUnion : (closure U)ᶜ = ⋃ j : Option I,A j := by
    rw [hcl,compl_sdiff,compl_filled_side_eq_outside,hinsideUnion,iUnion_option]
    exact union_comm _ _
  rw [hUnion,component_range_encard_iUnion_disjoint_open_family A hopen hconn hpair]
  have hIcard : Fintype.card I = t.card := by simp [I]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_option,hIcard]
  exact_mod_cast hcard.symm

end MCWDClassification


