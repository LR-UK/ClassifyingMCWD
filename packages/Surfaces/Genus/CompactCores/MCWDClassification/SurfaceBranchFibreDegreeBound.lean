module
public import MCWDClassification.OpenMapFiniteFibreLowerBound
public import MCWDClassification.HomotopyCoreFibreTransport
public import MCWDClassification.CompactSurfaceCoverDegree
public import Mathlib.Topology.Perfect

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A finite set has dense complement in any complex-charted surface.
This uses the actual open complex chart, without connectedness assumptions
on the whole surface or a global perfect-space instance. -/
theorem dense_compl_finite_complex_charted_surface
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (B : Set N) (hB : B.Finite) : Dense Bᶜ := by
  apply dense_iff_inter_open.mpr
  intro V hVo hV
  obtain ⟨a, ha⟩ := hV
  let c := chartAt ℂ a
  have hW : IsOpen (c '' (V ∩ c.source)) :=
    c.isOpen_image_of_subset_source (hVo.inter c.open_source) inter_subset_right
  have hWne : (c '' (V ∩ c.source)).Nonempty :=
    ⟨c a, a, ⟨ha, mem_chart_source ℂ a⟩, rfl⟩
  have hD : Dense (c '' B)ᶜ := by
    simpa only [sdiff_eq, univ_inter] using dense_univ.sdiff_finite (hB.image c)
  obtain ⟨w, hwB, z, hz, hzw⟩ := hD.exists_mem_open hW hWne
  refine ⟨z, hz.1, ?_⟩
  intro hzB
  exact hwB ⟨z, hzB, hzw⟩

/-- In the interior of a target set, any finite branch fibre is bounded
by the common regular covering fibre. The punctured target's path
connectedness is an explicit input supplied by its constructed core
homotopy equivalence; no compactness is assumed for that punctured set. -/
theorem finite_fibre_card_le_regular_covering_fibre
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ChartedSpace ℂ N]
    (f : M → N) (ho : IsOpenMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (S B : Set N) (hB : B.Finite) [PathConnectedSpace ↥(S \ B)]
    (hcov : IsCoveringMap ((S \ B).restrictPreimage f))
    (a : ↥(S \ B)) (y : N) (hy : y ∈ interior S) :
    Nat.card ↥(f ⁻¹' {y}) ≤ Nat.card ↥(f ⁻¹' {a.val}) := by
  have hlo := open_map_finite_fibre_eventually_nat_card_ge f ho hfin y
  obtain ⟨V, hVsub, hVo, hyV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hlo (isOpen_interior.mem_nhds hy))
  obtain ⟨z, hzB, hzV⟩ :=
    (dense_compl_finite_complex_charted_surface B hB).exists_mem_open hVo ⟨y, hyV⟩
  have hzS : z ∈ S \ B := ⟨interior_subset (hVsub hzV).2, hzB⟩
  let p := (S \ B).restrictPreimage f
  calc
    Nat.card ↥(f ⁻¹' {y}) ≤ Nat.card ↥(f ⁻¹' {z}) := (hVsub hzV).1
    _ = Nat.card {x : ↥(f ⁻¹' (S \ B)) // p x = ⟨z, hzS⟩} :=
      restrictPreimage_nat_card_fibre f (S \ B) ⟨z, hzS⟩
    _ = Nat.card {x : ↥(f ⁻¹' (S \ B)) // p x = a} :=
      covering_nat_card_fibres_eq p hcov ⟨z, hzS⟩ a
    _ = Nat.card ↥(f ⁻¹' {a.val}) :=
      (restrictPreimage_nat_card_fibre f (S \ B) a).symm

#print axioms dense_compl_finite_complex_charted_surface
#print axioms finite_fibre_card_le_regular_covering_fibre
end MCWDClassification
