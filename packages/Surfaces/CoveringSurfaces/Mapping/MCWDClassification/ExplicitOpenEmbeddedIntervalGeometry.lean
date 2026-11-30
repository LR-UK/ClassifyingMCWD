module
public import MCWDClassification.RealChartClosedArcGeometry

@[expose] public section
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The explicit OPEN interval image is dense in the literal CLOSED
interval image, without identifying it with ambient carrier interior. -/
theorem continuous_interval_image_closure_open_image
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (γ : ℝ → K) {a b : ℝ} (hab : a < b) (hc : ContinuousOn γ (Icc a b)) :
    closure (γ '' Ioo a b) = γ '' Icc a b := by
  have hclosed : IsClosed (γ '' Icc a b) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) hclosed
  · have hc' : ContinuousOn γ (closure (Ioo a b)) := by
      rw [closure_Ioo hab.ne]
      exact hc
    simpa only [closure_Ioo hab.ne] using hc'.image_closure

/-- For an actual embedded interval, removing its explicit open-parameter
image leaves EXACTLY its two endpoints. No ambient-interior equality is
used, so the statement also applies at a true carrier boundary. -/
theorem embedded_interval_closed_image_sdiff_open_image
    {K : Type*} (γ : ℝ → K) {a b : ℝ} (hab : a < b)
    (hi : InjOn γ (Icc a b)) :
    (γ '' Icc a b) \ (γ '' Ioo a b) = {γ a,γ b} := by
  ext x
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hnot⟩
    by_cases hta : t = a
    · exact Or.inl (congrArg γ hta)
    by_cases htb : t = b
    · exact Or.inr (mem_singleton_iff.mpr (congrArg γ htb))
    exact (hnot ⟨t,⟨lt_of_le_of_ne ht.1 (fun h => hta h.symm),lt_of_le_of_ne ht.2 htb⟩,rfl⟩).elim
  · intro hx
    rcases hx with hxa | hxb
    · subst x
      refine ⟨⟨a,⟨le_rfl,hab.le⟩,rfl⟩,?_⟩
      rintro ⟨t,ht,he⟩
      exact (ne_of_gt ht.1) (hi (Ioo_subset_Icc_self ht) ⟨le_rfl,hab.le⟩ he)
    · obtain rfl := mem_singleton_iff.mp hxb
      refine ⟨⟨b,⟨hab.le,le_rfl⟩,rfl⟩,?_⟩
      rintro ⟨t,ht,he⟩
      exact (ne_of_lt ht.2) (hi (Ioo_subset_Icc_self ht) ⟨hab.le,le_rfl⟩ he)

/-- An explicitly open embedded subarc has compact closed carrier,
preconnected dense open edge, and open-edge frontier exactly its distinct
endpoints. This does not replace its edge by ambient interior(carrier). -/
theorem explicit_open_embedded_interval_geometry
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (γ : ℝ → K) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (ho : IsOpen (γ '' Ioo a b)) :
    IsCompact (γ '' Icc a b) ∧ IsClosed (γ '' Icc a b) ∧
      IsPreconnected (γ '' Ioo a b) ∧
      closure (γ '' Ioo a b) = γ '' Icc a b ∧
      frontier (γ '' Ioo a b) = {γ a,γ b} ∧ γ a ≠ γ b := by
  have hcompact : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hc
  have hdense := continuous_interval_image_closure_open_image γ hab hc
  refine ⟨hcompact,hcompact.isClosed,
    isPreconnected_Ioo.image γ (hc.mono Ioo_subset_Icc_self),hdense,?_,?_⟩
  · rw [ho.frontier_eq,hdense]
    exact embedded_interval_closed_image_sdiff_open_image γ hab hi
  · intro he
    exact hab.ne (hi ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ he)

end MCWDClassification

