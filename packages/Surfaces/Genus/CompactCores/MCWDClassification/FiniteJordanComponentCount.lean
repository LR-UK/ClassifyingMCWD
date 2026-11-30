module
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- In a finite disjoint closed cover, each member is also open. -/
theorem isClopen_of_finite_disjoint_closed_cover
    {X : Type*} [TopologicalSpace X] (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = univ)
    (hclosed : ∀ C ∈ J, IsClosed C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (C : Set X) (hC : C ∈ J) : IsClopen C := by
  classical
  have heq : Cᶜ = ⋃ D ∈ J.erase C, D := by
    ext x
    simp only [mem_compl_iff,mem_iUnion,exists_prop]
    constructor
    · intro hx
      have hxall : x ∈ ⋃ D ∈ J, D := by rw [hcover]; trivial
      obtain ⟨D,hD,hDx⟩ : ∃ D, D ∈ J ∧ x ∈ D := by
        simpa only [mem_iUnion,exists_prop] using hxall
      refine ⟨D,Finset.mem_erase.mpr ⟨?_,hD⟩,hDx⟩
      intro hDC
      exact hx (hDC ▸ hDx)
    · rintro ⟨D,hD,hDx⟩ hx
      exact Set.disjoint_left.mp
        (hdis D (Finset.mem_of_mem_erase hD) C hC (Finset.mem_erase.mp hD).1) hDx hx
  have hcompl : IsClosed Cᶜ := by
    rw [heq]
    exact isClosed_biUnion_finset (fun D hD => hclosed D (Finset.mem_of_mem_erase hD))
  exact ⟨hclosed C hC,by simpa only [compl_compl] using hcompl.isOpen_compl⟩

/-- Mathlib's clopen-cover equivalence identifies this exact finite Jordan
family with the actual connected components, without counting auxiliary charts. -/
def connectedComponentsEquivFiniteJordanCover
    {X : Type*} [TopologicalSpace X] [T2Space X] (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = univ)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) :
    ConnectedComponents X ≃ J := by
  classical
  let U : J → Set X := fun C => C.val
  have hclopen : ∀ C : J, IsClopen (U C) := fun C =>
    isClopen_of_finite_disjoint_closed_cover J hcover
      (fun D hD => (hJordan D hD).isClosed) hdis C C.property
  have hdisU : Pairwise (fun C D : J => Disjoint (U C) (U D)) := by
    intro C D hne
    exact hdis C C.property D D.property (fun h => hne (Subtype.ext h))
  have hu : (⋃ C : J, U C) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ C ∈ J, C := by rw [hcover]; trivial
    obtain ⟨C,hC,hxC⟩ : ∃ C, C ∈ J ∧ x ∈ C := by
      simpa only [mem_iUnion,exists_prop] using hx
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,hxC⟩
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisU hu
    (fun C => (hJordan C C.property).isConnected)

/-- The number of actual components equals the number of members of the
finite disjoint Jordan cover. -/
theorem card_connectedComponents_finite_jordan_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = univ)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) :
    Nat.card (ConnectedComponents X) = J.card := by
  classical
  exact (Nat.card_congr (connectedComponentsEquivFiniteJordanCover J hcover hJordan hdis)).trans
    (by simp only [Nat.card_eq_fintype_card,Fintype.card_coe])


/-- A Jordan curve contained in B remains the same Jordan curve when
regarded as a subset of the subspace B. -/
theorem isJordanCurve_preimage_subtype_of_subset
    {X : Type*} [TopologicalSpace X] (B C : Set X)
    (hC : TauCeti.IsJordanCurve C) (hCB : C ⊆ B) :
    TauCeti.IsJordanCurve ((Subtype.val : B → X) ⁻¹' C) := by
  let e : ((Subtype.val : B → X) ⁻¹' C) ≃ₜ C := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,hCB x.property⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨h⟩ := TauCeti.isJordanCurve_iff.mp hC
  exact TauCeti.isJordanCurve_iff.mpr ⟨e.trans h⟩

/-- Count a finite disjoint Jordan family covering the specified subspace B,
rather than assuming it covers the whole ambient space. -/
theorem card_connectedComponents_finite_jordan_subspace_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] (B : Set X) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = B)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) :
    Nat.card (ConnectedComponents B) = J.card := by
  classical
  have hsub : ∀ C ∈ J, C ⊆ B := by
    intro C hC x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hC,hx⟩⟩
  let J' := J.image (fun C => (Subtype.val : B → X) ⁻¹' C)
  have hinj : Set.InjOn (fun C => (Subtype.val : B → X) ⁻¹' C) (↑J : Set (Set X)) := by
    intro C hC D hD hCD
    change (Subtype.val : B → X) ⁻¹' C = (Subtype.val : B → X) ⁻¹' D at hCD
    apply Set.Subset.antisymm
    · intro x hx
      have hxB : x ∈ B := hsub C hC hx
      let z : B := ⟨x,hxB⟩
      have hh : z ∈ (Subtype.val : B → X) ⁻¹' C := hx
      have hhD : z ∈ (Subtype.val : B → X) ⁻¹' D := hCD ▸ hh
      exact hhD
    · intro x hx
      have hxB : x ∈ B := hsub D hD hx
      let z : B := ⟨x,hxB⟩
      have hh : z ∈ (Subtype.val : B → X) ⁻¹' D := hx
      have hhC : z ∈ (Subtype.val : B → X) ⁻¹' C := hCD.symm ▸ hh
      exact hhC
  have hcard : J'.card = J.card := Finset.card_image_iff.mpr hinj
  have hcover' : (⋃ C ∈ J', C) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.val ∈ ⋃ C ∈ J, C := by rw [hcover]; exact x.property
    obtain ⟨C,hC,hxC⟩ : ∃ C, C ∈ J ∧ x.val ∈ C := by
      simpa only [mem_iUnion,exists_prop] using hx
    exact mem_iUnion.mpr ⟨(Subtype.val : B → X) ⁻¹' C,
      mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨C,hC,rfl⟩,hxC⟩⟩
  have hJordan' : ∀ C ∈ J', TauCeti.IsJordanCurve C := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact isJordanCurve_preimage_subtype_of_subset B D (hJordan D hD) (hsub D hD)
  have hdis' : ∀ C ∈ J', ∀ D ∈ J', C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD
    have hAE : A ≠ E := fun h => hne (congrArg (fun C => (Subtype.val : B → X) ⁻¹' C) h)
    apply Set.disjoint_left.mpr
    intro x hxA hxE
    exact Set.disjoint_left.mp (hdis A hA E hE hAE) hxA hxE
  exact (card_connectedComponents_finite_jordan_cover J' hcover' hJordan' hdis').trans hcard

end MCWDClassification
#print axioms MCWDClassification.isClopen_of_finite_disjoint_closed_cover
#print axioms MCWDClassification.connectedComponentsEquivFiniteJordanCover
#print axioms MCWDClassification.card_connectedComponents_finite_jordan_cover

#print axioms MCWDClassification.isJordanCurve_preimage_subtype_of_subset
#print axioms MCWDClassification.card_connectedComponents_finite_jordan_subspace_cover
