module
public import MCWDClassification.OnePointClusterTransport
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Bornology
open scoped OnePoint
namespace MCWDClassification

/-- A CLOSED finite-plane set fails to accumulate at infinity exactly
when it is compact. The proof uses the actual OnePoint open embedding and
its closed-image criterion, not an assumed source compactness property. -/
theorem isCompact_of_infty_notMem_closure_coe_image
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (hInf : (∞ : OnePoint X) ∉ closure (((↑) : X → OnePoint X) '' A)) : IsCompact A := by
  have hcl : closure (((↑) : X → OnePoint X) '' A) = ((↑) : X → OnePoint X) '' A := by
    apply Subset.antisymm _ subset_closure
    intro q hq
    have hqInf : q ≠ (∞ : OnePoint X) := fun he => hInf (he ▸ hq)
    obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hqInf
    have hx : x ∈ ((↑) : X → OnePoint X) ⁻¹'
        closure (((↑) : X → OnePoint X) '' A) := hq
    rw [OnePoint.isOpenMap_coe.preimage_closure_eq_closure_preimage OnePoint.continuous_coe,
      preimage_image_eq _ OnePoint.coe_injective,hA.closure_eq] at hx
    exact mem_image_of_mem _ hx
  have hc : IsClosed (((↑) : X → OnePoint X) '' A) := closure_eq_iff_isClosed.mp hcl
  exact (OnePoint.isClosed_image_coe.mp hc).2

/-- In the actual isolated-infinity branch, the finite source frontier is
PROVED compact and therefore bounded. This is precisely the finite-plane
geometric input for the remaining isolated-singularity/Picard argument;
no extension or Picard conclusion is assumed or asserted. -/
theorem finite_frontier_compact_bounded_of_infinity_not_accumulation
    (U : Set ℂ)
    (hInf : (∞ : OnePoint ℂ) ∉ closure (((↑) : ℂ → OnePoint ℂ) '' frontier U)) :
    IsCompact (frontier U) ∧ IsBounded (frontier U) := by
  have hc := isCompact_of_infty_notMem_closure_coe_image isClosed_frontier hInf
  exact ⟨hc,hc.isBounded⟩

end MCWDClassification

