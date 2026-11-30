module
public import MCWDClassification.SurfaceActualFrontierTriangleAttachments
public import MCWDClassification.FiniteJordanComponentCount

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- Regard the geometric frontier either in the compact core or in its
original ambient space; this changes no topological data. -/
def coreFrontierHomeomorph {X : Type*} [TopologicalSpace X] (S : Set X) :
    {x : closure S | x.val ∈ frontier S} ≃ₜ frontier S where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,frontier_subset_closure x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The actual boundary-component count is unchanged by that inclusion. -/
theorem coreFrontier_connectedComponents_card
    {X : Type*} [TopologicalSpace X] (S : Set X) :
    Nat.card (ConnectedComponents {x : closure S | x.val ∈ frontier S}) =
      Nat.card (ConnectedComponents (frontier S)) := by
  let e := coreFrontierHomeomorph S
  have hfib (y : frontier S) : IsConnected (e ⁻¹' {y}) := by
    have heq : e ⁻¹' {y} = {e.symm y} := by
      ext x
      change e x = y ↔ x = e.symm y
      constructor
      · intro hx
        exact e.injective (hx.trans (e.apply_symm_apply y).symm)
      · intro hx
        rw [hx,e.apply_symm_apply]
    rw [heq]
    exact isConnected_singleton
  let ec := (e.isOpenMap.isQuotientMap e.continuous e.surjective).isCoinducing.connectedComponentsHomeomorph hfib
  exact Nat.card_congr ec.toEquiv

/-- The actual finite gluing fills exactly the actual boundary-circle
family, and its Euler increment is the actual boundary-component count.
The required boundaryless-surface and genus certificates remain separate. -/
theorem exists_actual_core_attachments_with_boundary_count
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hcpt : IsCompact (closure S)) (hconn : IsConnected (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hH : finiteHomologyType ℚ (TopCat.of (closure S))) :
    ∃ J : Finset (Set (closure S)),
      (⋃ C ∈ J, C) = {x : closure S | x.val ∈ frontier S} ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) ∧
      J.card = Nat.card (ConnectedComponents (frontier S)) ∧
      ∃ (P : TopCat) (i : TopCat.of (closure S) ⟶ P),
        JordanTriangleAttachments (TopCat.of (closure S)) P i J.toList ∧
        IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
        finiteHomologyType ℚ P ∧
        eulerChar ℚ P = eulerChar ℚ (TopCat.of (closure S)) +
          (Nat.card (ConnectedComponents (frontier S)) : ℤ) := by
  obtain ⟨J,hcover,hJordan,hdis,P,i,hsteps,hi,hPc,hPt,hPn,hPh,hPe⟩ :=
    exists_actual_core_frontier_triangle_attachments S hcpt hconn hboundary hH
  have hcard := card_connectedComponents_finite_jordan_subspace_cover
    {x : closure S | x.val ∈ frontier S} J hcover hJordan hdis
  have hJcard : J.card = Nat.card (ConnectedComponents (frontier S)) :=
    hcard.symm.trans (coreFrontier_connectedComponents_card S)
  refine ⟨J,hcover,hJordan,hdis,hJcard,P,i,hsteps,hi,hPc,hPt,hPn,hPh,?_⟩
  simpa only [hJcard] using hPe

end MCWDClassification
#print axioms MCWDClassification.coreFrontierHomeomorph
#print axioms MCWDClassification.coreFrontier_connectedComponents_card
#print axioms MCWDClassification.exists_actual_core_attachments_with_boundary_count
