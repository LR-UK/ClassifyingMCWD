module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
open Set Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A finite fibre in an open plane domain admits disjoint closed discs,
contained in that domain, each containing only its central fibre point.
This reuses Mathlib's finite Hausdorff separation and metric neighbourhood
basis; radii may depend on the point and no fibre is assumed nonempty. -/
theorem exists_finite_fibre_local_discs {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (y : ℂ) (hfin : (U ∩ f ⁻¹' {y}).Finite) :
    ∃ r : ↥(U ∩ f ⁻¹' {y}) → ℝ, (∀ a, 0 < r a) ∧
      (∀ (a : ↥(U ∩ f ⁻¹' {y})), closedBall (a : ℂ) (r a) ⊆ U) ∧
      Pairwise (fun (a b : ↥(U ∩ f ⁻¹' {y})) => Disjoint (closedBall (a : ℂ) (r a))
        (closedBall (b : ℂ) (r b))) ∧
      ∀ (a : ↥(U ∩ f ⁻¹' {y})) (z : ℂ), z ∈ closedBall (a : ℂ) (r a) → z ≠ (a : ℂ) → f z ≠ f a := by
  classical
  obtain ⟨O, hO, hsep⟩ := hfin.t2_separation
  have hrad (a : ↥(U ∩ f ⁻¹' {y})) :
      ∃ r : ℝ, 0 < r ∧ closedBall (a : ℂ) r ⊆ U ∩ O a := by
    exact nhds_basis_closedBall.mem_iff.mp
      ((hU.inter (hO a).2).mem_nhds ⟨a.property.1, (hO a).1⟩)
  choose r hr hsub using hrad
  have hpair : Pairwise (fun (a b : ↥(U ∩ f ⁻¹' {y})) => Disjoint (closedBall (a : ℂ) (r a))
      (closedBall (b : ℂ) (r b))) := by
    intro a b hab
    exact (hsep a.property b.property (Subtype.coe_injective.ne hab)).mono
      ((hsub a).trans inter_subset_right) ((hsub b).trans inter_subset_right)
  refine ⟨r, hr, fun a => (hsub a).trans inter_subset_left, hpair, ?_⟩
  intro a z hz hza hfz
  have hzF : z ∈ U ∩ f ⁻¹' {y} := ⟨(hsub a hz).1, hfz.trans a.property.2⟩
  let b : ↥(U ∩ f ⁻¹' {y}) := ⟨z, hzF⟩
  have hab : a ≠ b := fun h => hza (congrArg Subtype.val h).symm
  exact disjoint_left.mp (hpair hab) hz (mem_closedBall_self (hr b).le)

end MCWDClassification
