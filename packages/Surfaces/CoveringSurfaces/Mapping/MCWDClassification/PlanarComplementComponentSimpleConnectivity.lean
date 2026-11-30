module
public import EremenkosConjecture.PlaneSimpleConnectivity
@[expose] public section
noncomputable section
open Set Bornology
namespace MCWDClassification

/-- Existing planar full-filling neighbourhoods also prove simple
connectivity of EACH actual component, without requiring the original
open set to be connected or its slit closure to be Jordan. -/
theorem isSimplyConnected_component_of_no_bounded_complement_components
    {U : Set ℂ} (hU : IsOpen U)
    (hcomp : ComplexApproximation.NoBoundedComplementComponents U)
    (x : ℂ) (hx : x ∈ U) : IsSimplyConnected (connectedComponentIn U x) := by
  apply FunctionTheory.isSimplyConnected_of_compact_connected_subsets
    hU.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hx)
  intro K hK hKc hKV
  obtain ⟨W,_,hWs,hKW,_,hWU⟩ :=
    EremenkosConjecture.exists_simplyConnected_neighbourhood_of_noBoundedComplementComponents
      hK hKc hU (hKV.trans (connectedComponentIn_subset U x)) hcomp
  let : SimplyConnectedSpace W := hWs
  have hWpre : IsPreconnected W := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨k,hk⟩ := hKc.nonempty
  have hWU' : W ⊆ U := subset_closure.trans hWU
  have hWinto := hWpre.subset_connectedComponentIn (hKW hk) hWU'
  have hcc := connectedComponentIn_eq (hKV hk)
  have hWV : W ⊆ connectedComponentIn U x := by
    rw [hcc]
    exact hWinto
  exact ⟨W,hWs,hKW,hWV⟩

/-- Every ACTUAL complementary component of an unbounded connected closed
plane barrier is simply connected. The native compact-filling criterion
is reused; no Jordan-cell/PL/crosscut decomposition premise is inserted. -/
theorem isSimplyConnected_component_compl_of_closed_connected_unbounded
    {S : Set ℂ} (hS : IsClosed S) (hSc : IsPreconnected S)
    (hSu : ¬ IsBounded S) (x : ℂ) (hx : x ∉ S) :
    IsSimplyConnected (connectedComponentIn Sᶜ x) := by
  apply isSimplyConnected_component_of_no_bounded_complement_components hS.isOpen_compl _ x hx
  intro z hz hb
  have hzS : z ∈ S := by simpa only [mem_compl_iff,not_not] using hz
  have hs : S ⊆ connectedComponentIn S z := hSc.subset_connectedComponentIn hzS (Subset.refl S)
  exact hSu ((show IsBounded (connectedComponentIn S z) from by simpa only [compl_compl] using hb).subset hs)

end MCWDClassification
