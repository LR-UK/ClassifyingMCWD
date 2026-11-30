module
public import MCWDClassification.JordanLocalRealArcs

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A Jordan curve is open in a space having real-coordinate charts at
all points of that curve. This is the local whole-leaf step. -/
theorem isOpen_jordan_curve_of_real_charts
    {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : TauCeti.IsJordanCurve J)
    (hcharts : ∀ p ∈ J, ∃ e : OpenPartialHomeomorph X ℝ, p ∈ e.source) :
    IsOpen J := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨e, hpE⟩ := hcharts p hp
  obtain ⟨α, ε, hε, hc, h0, hi, hα⟩ :=
    jordan_curve_real_arc_in_neighbourhood hJ hp e.open_source hpE
  have hmaps : MapsTo α (Icc (-ε) ε) e.source := fun t ht => (hα ht).2
  have hcomp : ContinuousOn (fun t => e (α t)) (Icc (-ε) ε) :=
    e.continuousOn.comp hc.continuousOn hmaps
  have hinj : InjOn (fun t => e (α t)) (Icc (-ε) ε) := by
    intro s hs t ht he
    exact hi hs ht (e.injOn (hmaps hs) (hmaps ht) he)
  have hn := real_arc_image_mem_nhds (fun t => e (α t))
    (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩) hcomp hinj
  rw [h0] at hn
  have hpre := (e.continuousAt hpE).preimage_mem_nhds hn
  filter_upwards [hpre, e.open_source.mem_nhds hpE] with z hz hzE
  obtain ⟨s, hs, he⟩ := hz
  have hsz : α s = z := e.injOn (hmaps hs) hzE he
  exact hsz ▸ (hα hs).1

/-- In a connected Hausdorff space locally modelled on the real line,
a Jordan curve exhausts the space. -/
theorem jordan_curve_eq_univ_of_real_charts
    {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {J : Set X} (hJ : TauCeti.IsJordanCurve J)
    (hcharts : ∀ p ∈ J, ∃ e : OpenPartialHomeomorph X ℝ, p ∈ e.source) :
    J = univ :=
  (show IsClopen J from ⟨hJ.isClosed, isOpen_jordan_curve_of_real_charts hJ hcharts⟩).eq_univ
    hJ.nonempty

end MCWDClassification
