module
public import MCWDClassification.SurfaceGenusZeroEuler
public import MCWDClassification.SurfaceActualCoreGenusZero
public import MCWDClassification.SurfaceActualCoreClosedFilling

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- Apply the checked actual capping and Euler increment to a genus-zero
bordered core. Its Euler characteristic is two minus the actual number
of geometric boundary components. No numerical genus is assumed. -/
theorem bordered_core_euler_eq_two_sub_boundary_count_of_genusZero
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S) (hcpt : IsCompact (closure S))
    (hconn : IsConnected (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hH : finiteHomologyType ℚ (TopCat.of (closure S)))
    (hgenus : SurfaceGenusZero S) :
    eulerChar ℚ (TopCat.of (closure S)) =
      2 - (Nat.card (ConnectedComponents (frontier S)) : ℤ) := by
  classical
  obtain ⟨K,hcover,hJordan,hdis,_hcount,P,i,steps,_hi,hPc,hPt,hPn,
      hcharts,_hsecond,_hHP,hχ⟩ :=
    exists_actual_core_filling_with_planar_atlas S hS hcpt hconn hboundary hH
  let : CompactSpace P := hPc
  let : T2Space P := hPt
  let : ConnectedSpace P := hPn
  let : ChartedSpace ℂ P := Classical.choice hcharts
  have hPg := actual_finite_filling_genusZero_of_open_interior_genusZero
    S hS K hcover hJordan hdis hboundary steps hgenus
  have htwo := eulerChar_eq_two_of_compact_surfaceGenusZero P hPg
  rw [htwo] at hχ
  linarith

end MCWDClassification
#print axioms MCWDClassification.bordered_core_euler_eq_two_sub_boundary_count_of_genusZero
