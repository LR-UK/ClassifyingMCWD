module
public import MCWDClassification.AhlforsPolygonalFiniteMetricAtlas
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology NNReal
namespace MCWDClassification
/-- Compactness turns ACTUAL occupied bilipschitz boundary charts into a
uniform finite atlas. This is the existing polygonal-atlas selection proof
with its quantitative chart construction kept as an explicit reusable input;
actual target-cell applications DERIVE that input from original geometry. -/
theorem compact_frontier_exists_uniform_occupied_metric_atlas
    {U : Set ℂ} (hc : IsCompact (frontier U))
    (hcharts : ∀ p : frontier U,∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ (p : ℂ) ∈ V ∧
      (∀ z ∈ V,z ∈ frontier U ↔ (e z).im = 0) ∧
      (∀ z ∈ V,z ∈ U ↔ 0 < (e z).im)) :
    ∃ (T : Finset (frontier U)) (K K' : NNReal)
      (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ),
      1 ≤ K ∧ 1 ≤ K' ∧ 0 < δ ∧
      (∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
        IsOpen (V i) ∧ (∀ z ∈ V i,z ∈ frontier U ↔ (e i z).im = 0) ∧
        (∀ z ∈ V i,z ∈ U ↔ 0 < (e i z).im)) ∧
      (∀ p ∈ frontier U,∃ i ∈ T,ball p δ ⊆ V i) := by
  classical
  choose k k' e V _he0 hL hLi hV hpV haxis hside using hcharts
  have hcover : frontier U ⊆ ⋃ i : frontier U,V i := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover V hV hcover
  have hcover' : frontier U ⊆ ⋃ i : T,V i.val := by
    intro p hp
    obtain ⟨i,hi,hpVi⟩ := mem_iUnion₂.mp (hT hp)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hpVi⟩
  obtain ⟨δ,hδ,hδcover⟩ := lebesgue_number_lemma_of_metric hc
    (fun i : T => hV i.val) hcover'
  refine ⟨T,1+T.sup k,1+T.sup k',e,V,δ,?_,?_,hδ,?_,?_⟩
  · exact le_add_of_nonneg_right zero_le
  · exact le_add_of_nonneg_right zero_le
  · intro i hi
    have hk : k i ≤ 1+T.sup k :=
      (Finset.le_sup hi).trans (le_add_of_nonneg_left zero_le)
    have hki : k' i ≤ 1+T.sup k' :=
      (Finset.le_sup hi).trans (le_add_of_nonneg_left zero_le)
    exact ⟨(hL i).weaken hk,(hLi i).weaken hki,hV i,haxis i,hside i⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hδcover p hp
    exact ⟨i.val,i.property,hi⟩

end MCWDClassification
