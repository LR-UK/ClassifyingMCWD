module
public import FunctionTheory.Conformal.CompactConformalInverse
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Compactness and local injectivity at the ACTUAL fibre give upper
semicontinuity of its cardinality. Local injectivity is needed only over
the selected value, not throughout the compact source. All nearby fibres
are confined to derived inverse neighbourhoods by compact image exclusion. -/
theorem compact_fibre_eventually_encard_le_of_local_injectivity
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (y : ℂ)
    (hlocal : ∀ p ∈ K,f p = y → ∃ O : Set ℂ,IsOpen O ∧ p ∈ O ∧ InjOn f O) :
    ∀ᶠ w in 𝓝 y,(K ∩ f ⁻¹' {w}).encard ≤ (K ∩ f ⁻¹' {y}).encard := by
  classical
  let F := K ∩ f ⁻¹' {y}
  choose O hOo hpO hOi using (fun p : F => hlocal p p.property.1 p.property.2)
  let S := ⋃ p : F,O p
  have hSo : IsOpen S := isOpen_iUnion hOo
  have hbad : IsCompact (f '' (K \ S)) :=
    (hK.diff hSo).image_of_continuousOn (hf.mono sdiff_subset)
  have hynot : y ∉ f '' (K \ S) := by
    rintro ⟨p,⟨hpK,hpS⟩,hpy⟩
    exact hpS (mem_iUnion.mpr ⟨⟨p,hpK,hpy⟩,hpO ⟨p,hpK,hpy⟩⟩)
  filter_upwards [hbad.isClosed.isOpen_compl.mem_nhds hynot] with w hw
  have hcovered (x : ↥(K ∩ f ⁻¹' {w})) : ∃ p : F,x.val ∈ O p := by
    have hxS : x.val ∈ S := by
      by_contra h
      exact hw ⟨x.val,⟨x.property.1,h⟩,x.property.2⟩
    exact mem_iUnion.mp hxS
  choose label hlabel using hcovered
  have hi : Injective label := by
    intro x x' heq
    apply Subtype.ext
    apply hOi (label x) (hlabel x)
    · rw [heq]
      exact hlabel x'
    · exact x.property.2.trans x'.property.2.symm
  exact ENat.card_le_card_of_injective hi

/-- The analytic specialization retains possible critical points elsewhere
in K. Only points of the chosen fibre must be noncritical. The local inverse
neighbourhoods are constructed using the existing FunctionTheory theorem. -/
theorem compact_analytic_fibre_eventually_encard_le_of_noncritical_fibre
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (y : ℂ)
    (hd : ∀ p ∈ K,f p = y → deriv f p ≠ 0) :
    ∀ᶠ w in 𝓝 y,(K ∩ f ⁻¹' {w}).encard ≤ (K ∩ f ⁻¹' {y}).encard := by
  apply compact_fibre_eventually_encard_le_of_local_injectivity hK hf.continuousOn y
  intro p hp hpy
  have hfa : AnalyticOnNhd ℂ f {p} := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hf p hp
  have hfi : InjOn f {p} := by
    intro z hz w hw _
    exact (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hw).symm
  have hfd : ∀ z ∈ ({p} : Set ℂ),deriv f z ≠ 0 := by
    intro z hz
    simpa only [mem_singleton_iff.mp hz] using hd p hp hpy
  obtain ⟨q,hpq,hq,_hqa,_hqi⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective isCompact_singleton hfa hfi hfd
  refine ⟨q.source,q.open_source,hpq (mem_singleton p),?_⟩
  simpa only [hq] using q.injOn

end MCWDClassification
