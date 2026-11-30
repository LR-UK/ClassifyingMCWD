module
public import MCWDClassification.CompactRealChartClosedArcCover
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- A nonempty compact boundaryless real-charted carrier cannot admit a
continuous locally injective coordinate into the real line. An attained
maximum contradicts the EXISTING strict-monotonicity theorem on the
actual small chart interval. This supplies the compact-cycle obstruction,
not an assumed no-cycle or covering classification. -/
theorem compact_real_chart_not_continuous_locally_injective_real
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (hcharts : ∀ p : K,∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source)
    (φ : K → ℝ) (hc : Continuous φ)
    (hloc : ∀ p : K,∃ U : Set K,IsOpen U ∧ p ∈ U ∧ InjOn φ U) : False := by
  obtain ⟨p,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨e,hpe⟩ := hcharts p
  obtain ⟨U,hU,hpU,hUi⟩ := hloc p
  let W := e.source ∩ U
  have hW : IsOpen W := e.open_source.inter hU
  have hOW : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW inter_subset_left
  obtain ⟨a,b,_,hnhds,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hOW.mem_nhds (mem_image_of_mem e (show p ∈ W from ⟨hpe,hpU⟩)))
  have hep : e p ∈ Ioo a b := by
    rw [←interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have hab : a < b := hep.1.trans hep.2
  have htarget : Icc a b ⊆ e.target := by
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := hI ht
    exact e.map_source hx.1
  have hpreU (t : ℝ) (ht : t ∈ Icc a b) : e.symm t ∈ U := by
    obtain ⟨x,hx,hxt⟩ := hI ht
    have heq : e.symm t = x := by rw [←hxt];exact e.left_inv hx.1
    exact heq.symm ▸ hx.2
  let g := φ ∘ e.symm
  have hgc : ContinuousOn g (Icc a b) :=
    hc.comp_continuousOn (e.symm.continuousOn.mono htarget)
  have hgi : InjOn g (Icc a b) := by
    intro s hs t ht heq
    exact e.symm.injOn (htarget hs) (htarget ht) (hUi (hpreU s hs) (hpreU t ht) heq)
  have hgp : g (e p) = φ p := by dsimp [g];rw [e.left_inv hpe]
  have hbound (t : ℝ) : g t ≤ φ p := hmax (mem_univ (e.symm t))
  rcases hgc.strictMonoOn_of_injOn_Icc' hab.le hgi with hm | hm
  · have hh := hm (Ioo_subset_Icc_self hep) (right_mem_Icc.mpr hab.le) hep.2
    rw [hgp] at hh
    exact (not_lt_of_ge (hbound b)) hh
  · have hh := hm (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hep) hep.1
    rw [hgp] at hh
    exact (not_lt_of_ge (hbound a)) hh

end MCWDClassification
