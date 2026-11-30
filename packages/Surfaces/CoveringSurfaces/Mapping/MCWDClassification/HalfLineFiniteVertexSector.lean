module
public import MCWDClassification.HalfLineChartClosedArcPatches
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric
open scoped NNReal
namespace MCWDClassification

/-- A centred half-line chart gives one nonempty connected local sector
accumulating at its endpoint and avoiding every other prescribed vertex. -/
theorem exists_one_halfline_chart_sector_avoiding_finite_vertices
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (V : Set K) (hV : V.Finite) (v : K)
    (e : OpenPartialHomeomorph K NNReal) (hv : v ∈ e.source) (he0 : e v = 0) :
    ∃ U S : Set K,IsOpen U ∧ v ∈ U ∧ U ⊆ S ∪ {v} ∧
      IsPreconnected S ∧ S.Nonempty ∧ Disjoint S V ∧ v ∈ closure S := by
  let W : Set K := (V \ {v})ᶜ ∩ e.source
  have hW : IsOpen W := (hV.subset sdiff_subset).isClosed.isOpen_compl.inter e.open_source
  have hvW : v ∈ W := ⟨fun hh => hh.2 (mem_singleton v),hv⟩
  have hO : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW inter_subset_right
  have hzO : (0 : NNReal) ∈ e '' W := he0 ▸ mem_image_of_mem e hvW
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 hzO
  let b : NNReal := ⟨ε/2,by positivity⟩
  have hb : (0 : NNReal) < b := by change (0 : ℝ) < ε/2;positivity
  have hI : Icc 0 b ⊆ e '' W := by
    intro t ht
    apply hball
    change dist (t : ℝ) (0 : ℝ) < ε
    rw [Real.dist_eq]
    have ht' : (t : ℝ) ≤ ε/2 := ht.2
    apply abs_lt.mpr
    constructor <;> linarith [t.property]
  have htarget : Icc 0 b ⊆ e.target := by
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := hI ht
    exact e.map_source hx.2
  let U : Set K := e.symm '' Iio b
  let S : Set K := e.symm '' Ioo 0 b
  have hi : Iio b ⊆ Icc (0 : NNReal) b := fun t ht => ⟨zero_le,ht.le⟩
  have hUopen : IsOpen U := e.symm.isOpen_image_of_subset_source isOpen_Iio (hi.trans htarget)
  have hsymm0 : e.symm 0 = v := by rw [←he0];exact e.left_inv hv
  have hvU : v ∈ U := hsymm0 ▸ mem_image_of_mem e.symm hb
  have hSU : S ⊆ U := image_mono (fun _ ht => ht.2)
  have hUverts (y : K) (hy : y ∈ U) (hyV : y ∈ V) : y = v := by
    obtain ⟨t,ht,rfl⟩ := hy
    obtain ⟨x,hx,hxt⟩ := hI (hi ht)
    have hsymm : e.symm t = x := by rw [←hxt];exact e.left_inv hx.2
    have hn : e.symm t ∉ V \ {v} := by rw [hsymm];exact hx.1
    by_contra hne
    exact hn ⟨hyV,fun hh => hne (mem_singleton_iff.mp hh)⟩
  have havoid : Disjoint S V := by
    apply disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ hyV
    have hh := congrArg e (hUverts _ (hSU ⟨t,ht,rfl⟩) hyV)
    rw [e.right_inv (htarget (Ioo_subset_Icc_self ht)),he0] at hh
    exact (ne_of_gt ht.1) hh
  have hdense : closure S = e.symm '' Icc 0 b :=
    (ordered_chart_closed_arc_open_edge_geometry e 0 b hb htarget).2.2.2.2.1
  refine ⟨U,S,hUopen,hvU,?_,?_,?_,havoid,?_⟩
  · rintro y ⟨t,ht,rfl⟩
    by_cases ht0 : 0 < t
    · exact Or.inl ⟨t,⟨ht0,ht⟩,rfl⟩
    · right
      have htzero : t = 0 := le_antisymm (le_of_not_gt ht0) zero_le
      rw [htzero,hsymm0]
      exact mem_singleton v
  · exact isPreconnected_Ioo.image e.symm
      (e.symm.continuousOn.mono (Ioo_subset_Icc_self.trans htarget))
  · exact (nonempty_Ioo.mpr hb).image e.symm
  · rw [hdense]
    exact hsymm0 ▸ mem_image_of_mem e.symm (left_mem_Icc.mpr hb.le)

end MCWDClassification

