module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- The two EXISTING Mathlib circle paths give the exact open complementary
arcs, with their original endpoint closures. This retains literal paths
and supplies a component interface without choosing angular lifts. -/
theorem circle_path_two_open_arc_components {x y : Circle} (hne : x ≠ y) :
    let A := Circle.path x y '' Ioo (0 : unitInterval) 1
    let B := Circle.path y x '' Ioo (0 : unitInterval) 1
    IsOpen A ∧ IsConnected A ∧ closure A = range (Circle.path x y) ∧
    IsOpen B ∧ IsConnected B ∧ closure B = range (Circle.path y x) ∧
    Disjoint A B ∧ A ∪ B = ({x,y} : Set Circle)ᶜ := by
  have hopen (u v : Circle) (huv : u ≠ v) :
      IsOpen (Circle.path u v '' Ioo (0 : unitInterval) 1) := by
    rw [← Circle.compl_range_path huv.symm]
    exact (isCompact_range (Circle.path v u).continuous).isClosed.isOpen_compl
  have hconnected (u v : Circle) : IsConnected (Circle.path u v '' Ioo (0 : unitInterval) 1) :=
    (isConnected_Ioo (show (0 : unitInterval) < 1 by norm_num)).image _ (Circle.path u v).continuous.continuousOn
  have hclosure (u v : Circle) : closure (Circle.path u v '' Ioo (0 : unitInterval) 1) =
      range (Circle.path u v) := by
    apply Subset.antisymm
    · exact closure_minimal (image_subset_range _ _) (isCompact_range (Circle.path u v).continuous).isClosed
    · have hc : ContinuousOn (Circle.path u v) (closure (Ioo (0 : unitInterval) 1)) :=
        (Circle.path u v).continuous.continuousOn
      have hh := hc.image_closure
      have hcl : closure (Ioo (0 : unitInterval) 1) = univ := by
        rw [closure_Ioo (by norm_num : (0 : unitInterval) ≠ 1),← unitInterval.univ_eq_Icc]
      rwa [hcl,image_univ] at hh
  refine ⟨hopen x y hne,hconnected x y,hclosure x y,
    hopen y x hne.symm,hconnected y x,hclosure y x,?_,?_⟩
  · exact (Circle.disjoint_path_image_Ioc hne).mono (image_mono Ioo_subset_Ioc_self) (image_mono Ioo_subset_Ioc_self)
  · rw [← Circle.compl_range_path hne.symm,← Circle.compl_range_path hne,← compl_inter,
      inter_comm, Circle.range_path_inter_range_path hne]
end MCWDClassification
