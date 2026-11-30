module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.ProperSurfaceFiniteChartCircleFamily

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Near a frontier point of the selected finite disc union, exactly one
or two boundary circles are active and all other closed discs can be
excluded by an actual open neighbourhood. This is the local reduction
used before constructing the single-boundary or corner chart. -/
theorem selected_chart_disc_frontier_local_one_or_two
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    {f : M → N} {center : ι → N} {lower upper : ι → ℝ} {s : Finset ι}
    (S : SurfaceChartCircleSelection f center lower upper s)
    (hlo : ∀ i ∈ s, 0 ≤ lower i)
    (ht : ∀ i ∈ s, closedBall (chartAt ℂ (center i) (center i)) (upper i) ⊆
      (chartAt ℂ (center i)).target)
    (x : N)
    (hx : x ∈ frontier (⋃ i ∈ s,
      (chartAt ℂ (center i)).symm '' ball (chartAt ℂ (center i) (center i)) (S.radius i))) :
    let B := fun i => (chartAt ℂ (center i)).symm ''
      ball (chartAt ℂ (center i) (center i)) (S.radius i)
    let Ω := ⋃ i ∈ s, B i
    ∃ J : Finset ι, J ⊆ s ∧ J.Nonempty ∧ J.card ≤ 2 ∧
      (∀ i ∈ J, x ∈ surfaceChartCircle (center i) (S.radius i)) ∧
      ∃ V : Set N, IsOpen V ∧ x ∈ V ∧
        ∀ z ∈ V, z ∈ Ω ↔ ∃ i ∈ J, z ∈ B i := by
  classical
  let B := fun i => (chartAt ℂ (center i)).symm ''
    ball (chartAt ℂ (center i) (center i)) (S.radius i)
  let Ω := ⋃ i ∈ s, B i
  have hpos (i : ι) (hi : i ∈ s) : 0 < S.radius i :=
    lt_of_le_of_lt (hlo i hi) (S.bounds i hi).1
  have htarget (i : ι) (hi : i ∈ s) :
      closedBall (chartAt ℂ (center i) (center i)) (S.radius i) ⊆
        (chartAt ℂ (center i)).target :=
    (closedBall_subset_closedBall (S.bounds i hi).2.le).trans (ht i hi)
  have hBo (i : ι) (hi : i ∈ s) : IsOpen (B i) :=
    (surface_chart_disc_closure_frontier (center i) (S.radius i) (hpos i hi) (htarget i hi)).1
  have hBc (i : ι) (hi : i ∈ s) : IsCompact (closure (B i)) :=
    (surface_chart_disc_closure_frontier (center i) (S.radius i) (hpos i hi) (htarget i hi)).2.2.2.1
  have hBf (i : ι) (hi : i ∈ s) :
      frontier (B i) = surfaceChartCircle (center i) (S.radius i) :=
    (surface_chart_disc_closure_frontier (center i) (S.radius i) (hpos i hi) (htarget i hi)).2.2.2.2.1
  have hΩo : IsOpen Ω := isOpen_iUnion (fun i => isOpen_iUnion (fun hi => hBo i hi))
  have hxnot : x ∉ Ω := by
    intro h
    exact hx.2 (hΩo.interior_eq.symm ▸ h)
  let J := s.filter (fun i => x ∈ surfaceChartCircle (center i) (S.radius i))
  have hJsub : J ⊆ s := Finset.filter_subset _ _
  have active_of_closure (i : ι) (hi : i ∈ s) (hxi : x ∈ closure (B i)) : i ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    rw [← hBf i hi]
    refine ⟨hxi, ?_⟩
    rw [(hBo i hi).interior_eq]
    exact fun h => hxnot (mem_iUnion₂.mpr ⟨i, hi, h⟩)
  have hJne : J.Nonempty := by
    have hxcl : x ∈ closure Ω := hx.1
    rw [s.closure_biUnion B] at hxcl
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxcl
    exact ⟨i, active_of_closure i hi hxi⟩
  have hJcard : J.card ≤ 2 := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hgt
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hk' := Finset.mem_filter.mp hk
    exact disjoint_left.mp (S.noTriple i hi'.1 j hj'.1 k hk'.1 hij hjk hik)
      ⟨hi'.2, hj'.2⟩ hk'.2
  let V := (⋃ i ∈ s \ J, closure (B i))ᶜ
  have hVc : IsCompact (⋃ i ∈ s \ J, closure (B i)) :=
    (s \ J).isCompact_biUnion (fun i hi => hBc i (Finset.mem_sdiff.mp hi).1)
  have hxV : x ∈ V := by
    intro hxbad
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxbad
    exact (Finset.mem_sdiff.mp hi).2 (active_of_closure i (Finset.mem_sdiff.mp hi).1 hxi)
  refine ⟨J, hJsub, hJne, hJcard, fun i hi => (Finset.mem_filter.mp hi).2,
    V, hVc.isClosed.isOpen_compl, hxV, ?_⟩
  intro z hz
  constructor
  · intro hzΩ
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzΩ
    have hiJ : i ∈ J := by
      by_contra hn
      exact hz (mem_iUnion₂.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩, subset_closure hzi⟩)
    exact ⟨i, hiJ, hzi⟩
  · rintro ⟨i, hi, hzi⟩
    exact mem_iUnion₂.mpr ⟨i, hJsub hi, hzi⟩

#print axioms selected_chart_disc_frontier_local_one_or_two
end MCWDClassification
