module
public import MCWDClassification.AmbientEdgePhysicalChartIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- A countable disjoint physical chart partition induces genuine
measurable disjoint pieces in ONE retained analytic edge parameter. Exact
piecewise 1D substitution then reconstructs its whole weighted speed
integral. No source parameter partition or integral identity is supplied. -/
theorem ambient_edge_countable_physical_chart_regrouping
    {ι : Type*} [Countable ι] {S : Set ℂ} {β : ℝ → ℂ} {a b : ℝ}
    (hβ : AnalyticOnNhd ℝ β (Icc a b)) (hd : ∀ v ∈ Icc a b,deriv β v ≠ 0)
    (hi : InjOn β (Icc a b)) (hS : MapsTo β (Ioo a b) S)
    (D : ι → Set ℂ) (hD : ∀ i,MeasurableSet (D i))
    (hdis : Pairwise (Disjoint on D)) (hcover : β '' Ioo a b ⊆ ⋃ i,D i)
    (c : ι → OpenPartialHomeomorph ℂ ℂ)
    (hc : ∀ i,AnalyticOnNhd ℂ (c i) (c i).source)
    (hci : ∀ i,AnalyticOnNhd ℂ (c i).symm (c i).target)
    (hSc : ∀ i,∀ z ∈ (c i).source,z ∈ S ↔ (c i z).re = 0)
    (hDsub : ∀ i,D i ⊆ S ∩ (c i).source) :
    let A := fun i => Ioo a b ∩ β ⁻¹' D i
    let α := fun i => fun u : ℝ => (c i).symm ((u : ℂ)*Complex.I)
    let T := fun i => {u : ℝ | (u : ℂ)*Complex.I ∈ (c i).target} ∩
      α i ⁻¹' (D i ∩ β '' Ioo a b)
    MeasurableSet (β '' Ioo a b) ∧ (∀ i,MeasurableSet (A i)) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i,A i) = Ioo a b ∧
      ∀ W : ℂ → ℝ≥0∞,
        (∫⁻ v in Ioo a b,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2))) =
          ∑' i,∫⁻ u in T i,W (α i u) * ENNReal.ofReal
            (2*‖deriv (α i) u‖/(1+‖α i u‖^2)) := by
  let A := fun i => Ioo a b ∩ β ⁻¹' D i
  let α := fun i => fun u : ℝ => (c i).symm ((u : ℂ)*Complex.I)
  let T := fun i => {u : ℝ | (u : ℂ)*Complex.I ∈ (c i).target} ∩
    α i ⁻¹' (D i ∩ β '' Ioo a b)
  have hE : MeasurableSet (β '' Ioo a b) :=
    measurableSet_Ioo.image_of_continuousOn_injOn
      (hβ.continuousOn.mono Ioo_subset_Icc_self) (hi.mono Ioo_subset_Icc_self)
  have hAm (i : ι) : MeasurableSet (A i) :=
    continuousOn_measurable_relative_preimage measurableSet_Ioo
      (hβ.continuousOn.mono Ioo_subset_Icc_self) (hD i)
  have hAd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hvi hvj
    exact disjoint_left.mp (hdis hij) hvi.2 hvj.2
  have hAc : (⋃ i,A i) = Ioo a b := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv
      exact hi.1
    · intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨v,hv,rfl⟩)
      exact mem_iUnion.mpr ⟨i,hv,hi⟩
  have hAeq (i : ι) : Ioo a b ∩ β ⁻¹' (D i ∩ β '' Ioo a b) = A i := by
    ext v
    constructor
    · exact fun hv => ⟨hv.1,hv.2.1⟩
    · exact fun hv => ⟨hv.1,hv.2,⟨v,hv.1,rfl⟩⟩
  have hpiece (i : ι) (W : ℂ → ℝ≥0∞) :
      (∫⁻ v in A i,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2))) =
        ∫⁻ u in T i,W (α i u) * ENNReal.ofReal (2*‖deriv (α i) u‖/(1+‖α i u‖^2)) := by
    have hsub : D i ∩ β '' Ioo a b ⊆ (β '' Ioo a b) ∩ (c i).source :=
      fun _ hz => ⟨hz.2,(hDsub i hz.1).2⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hint⟩ :=
      ambient_edge_physical_chart_spherical_integral_compatibility ((hD i).inter hE)
        (hβ.mono Ioo_subset_Icc_self) (fun v hv => hd v (Ioo_subset_Icc_self hv))
        (hi.mono Ioo_subset_Icc_self) hS (c i) (hc i) (hci i) (hSc i) hsub
    simpa only [hAeq i] using hint W
  refine ⟨hE,hAm,hAd,hAc,?_⟩
  intro W
  calc
    (∫⁻ v in Ioo a b,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2))) =
        ∫⁻ v in ⋃ i,A i,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2)) := by rw [hAc]
    _ = ∑' i,∫⁻ v in A i,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2)) :=
      lintegral_iUnion hAm hAd _
    _ = _ := tsum_congr (fun i => hpiece i W)
end MCWDClassification
