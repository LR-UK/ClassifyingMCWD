module
public import MCWDClassification.AhlforsPolygonalBoundaryMetricCharts
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology NNReal ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Actual polygon frontier compactness selects finitely many occupied
metric charts, uniform forward/inverse constants and a positive Lebesgue
radius for every boundary-centered ball. No uniform-atlas premise is used. -/
theorem finite_jordan_polygon_exists_uniform_metric_atlas
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ (T : Finset (frontier U)) (K K' : NNReal)
      (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ),
      1 ≤ K ∧ 1 ≤ K' ∧ 0 < δ ∧
      (∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
        IsOpen (V i) ∧
        (∀ z ∈ V i,z ∈ frontier U ↔ (e i z).im = 0) ∧
        (∀ z ∈ V i,z ∈ U ↔ 0 < (e i z).im)) ∧
      (∀ p ∈ frontier U,∃ i ∈ T,ball p δ ⊆ V i) := by
  classical
  have hc : IsCompact (frontier U) := by
    rw [hfront]
    exact s.isCompact_biUnion (fun C hC => (hJ C hC).isCompact)
  choose k k' e V he0 hL hLi hV hpV haxis hside using
    (fun p : frontier U => finite_jordan_polygon_boundary_one_sided_bilipschitz_chart
      hU hUc s hJ hdis hfront hpoly p.property)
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

/-- A short actual path based at a boundary point fits in one of the
finite occupied chart windows, by the derived boundary Lebesgue radius. -/
theorem path_range_subset_of_variation_ball {p q : ℂ} {γ : Path p q}
    {L δ : ℝ} {V : Set ℂ} (hL : 0 ≤ L) (hLδ : L < δ)
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L) (hball : ball p δ ⊆ V) :
    range γ ⊆ V := by
  rintro z ⟨t,rfl⟩
  apply hball
  have he := (eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)).trans hvar
  rw [γ.source,edist_dist] at he
  exact ((ENNReal.ofReal_le_ofReal_iff hL).mp he).trans_lt hLδ

end MCWDClassification
