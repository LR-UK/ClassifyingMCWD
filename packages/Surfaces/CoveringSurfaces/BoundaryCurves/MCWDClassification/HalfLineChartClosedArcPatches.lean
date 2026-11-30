module
public import MCWDClassification.OrderedChartOpenArcGeometry
public import MCWDClassification.HalfLineChartsFromAmbientAxis
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped Topology NNReal
namespace MCWDClassification

/-- An actual half-line chart centred at zero contains a nondegenerate
compact initial interval. This uses relative openness at zero, not a
nonexistent two-sided real chart at the endpoint. -/
theorem exists_halfline_chart_initial_interval
    {K : Type*} [TopologicalSpace K] (e : OpenPartialHomeomorph K NNReal)
    {p : K} (hp : p ∈ e.source) (he0 : e p = 0) :
    ∃ b : NNReal,0 < b ∧ Icc 0 b ⊆ e.target := by
  have hz : (0 : NNReal) ∈ e.target := he0 ▸ e.map_source hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp e.open_target 0 hz
  let b : NNReal := ⟨ε/2,by positivity⟩
  have hb : (0 : NNReal) < b := by change (0 : ℝ) < ε/2;positivity
  refine ⟨b,hb,?_⟩
  intro t ht
  apply hball
  change dist (t : ℝ) (0 : ℝ) < ε
  rw [Real.dist_eq]
  have ht' : (t : ℝ) ≤ ε/2 := ht.2
  apply abs_lt.mpr
  constructor <;> linarith [t.property]

/-- Compact arc and regular OPEN EDGE at a true endpoint. The endpoint
lies in an actual open patch inside the carrier, while the regular edge
excludes it. Every carrier frontier point is the OTHER endpoint. -/
theorem halfline_chart_initial_arc_patch_geometry
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (e : OpenPartialHomeomorph K NNReal) (b : NNReal) (hb : 0 < b)
    (hI : Icc 0 b ⊆ e.target) :
    IsCompact (e.symm '' Icc 0 b) ∧ IsClosed (e.symm '' Icc 0 b) ∧
      IsOpen (e.symm '' Ioo 0 b) ∧ IsPreconnected (e.symm '' Ioo 0 b) ∧
      closure (e.symm '' Ioo 0 b) = e.symm '' Icc 0 b ∧
      frontier (e.symm '' Ioo 0 b) = {e.symm 0,e.symm b} ∧
      e.symm 0 ≠ e.symm b ∧ IsOpen (e.symm '' Iio b) ∧
      e.symm 0 ∈ e.symm '' Iio b ∧
      e.symm '' Iio b ⊆ e.symm '' Icc 0 b ∧
      frontier (e.symm '' Icc 0 b) ⊆ {e.symm b} := by
  obtain ⟨hK,hclosed,hopen,hconn,hdense,hfront,hne⟩ :=
    ordered_chart_closed_arc_open_edge_geometry e 0 b hb hI
  have hi : Iio b ⊆ Icc (0 : NNReal) b := fun t ht => ⟨(show (0 : NNReal) ≤ t from zero_le),ht.le⟩
  have hNopen : IsOpen (e.symm '' Iio b) :=
    e.symm.isOpen_image_of_subset_source isOpen_Iio (hi.trans hI)
  have hNsub : e.symm '' Iio b ⊆ e.symm '' Icc 0 b := image_mono hi
  refine ⟨hK,hclosed,hopen,hconn,hdense,hfront,hne,hNopen,⟨0,hb,rfl⟩,hNsub,?_⟩
  intro x hx
  have hxA : x ∈ e.symm '' Icc 0 b := hclosed.closure_eq ▸ hx.1
  obtain ⟨t,ht,rfl⟩ := hxA
  by_cases htb : t < b
  · exact False.elim (hx.2 (interior_maximal hNsub hNopen ⟨t,htb,rfl⟩))
  · have heq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
    exact mem_singleton_iff.mpr (congrArg e.symm heq)
end MCWDClassification
