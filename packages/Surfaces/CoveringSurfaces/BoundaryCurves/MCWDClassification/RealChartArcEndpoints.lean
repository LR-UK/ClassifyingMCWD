module
public import MCWDClassification.OrderedChartOpenArcGeometry
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- At a point possessing a real chart, an endpoint of an actual embedded
closed interval cannot belong to the ambient interior of that interval.
This is deliberately restricted to real charts: it fails at a genuine
half-line endpoint. The proof reuses Mathlib's interval monotonicity. -/
theorem embedded_interval_endpoint_not_interior_of_real_chart
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (γ : ℝ → K) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (t₀ : ℝ) (ht₀ : t₀ = a ∨ t₀ = b)
    (e : OpenPartialHomeomorph K ℝ) (he : γ t₀ ∈ e.source) :
    γ t₀ ∉ interior (γ '' Icc a b) := by
  intro hvi
  let A := γ '' Icc a b
  let W := e.source ∩ interior A
  have hW : IsOpen W := e.open_source.inter isOpen_interior
  have hvW : γ t₀ ∈ W := ⟨he,hvi⟩
  have hO : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW inter_subset_left
  obtain ⟨l,r,_,hnhds,hJ⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hO.mem_nhds (mem_image_of_mem e hvW))
  have hev : e (γ t₀) ∈ Ioo l r := by
    rw [←interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hnhds
  have hlr : l < r := hev.1.trans hev.2
  have htarget : Icc l r ⊆ e.target := by
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := hJ ht
    exact e.map_source hx.1
  let F : Icc a b → K := fun t => γ t
  have hF : Continuous F := hc.domRestrict
  have hFi : Injective F := fun x y hxy => Subtype.ext (hi x.property y.property hxy)
  let E : Icc a b ≃ₜ range F := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hmem (t : Icc l r) : e.symm t ∈ range F := by
    obtain ⟨x,hx,hxt⟩ := hJ t.property
    have hsymm : e.symm t = x := by rw [←hxt];exact e.left_inv hx.1
    obtain ⟨s,hs,hγs⟩ := interior_subset hx.2
    exact ⟨⟨s,hs⟩,by change γ s = e.symm t;rw [hsymm];exact hγs⟩
  let B : C(Icc l r,range F) :=
    ⟨fun t => ⟨e.symm t,hmem t⟩,
      ((e.symm.continuousOn.mono htarget).domRestrict).subtype_mk _⟩
  let g : C(Icc l r,ℝ) :=
    ⟨fun t => (E.symm (B t) : ℝ),
      continuous_subtype_val.comp (E.symm.continuous.comp B.continuous)⟩
  have hgi : Injective g := by
    intro s t hst
    have hE : E.symm (B s) = E.symm (B t) := Subtype.ext hst
    have hB := E.symm.injective hE
    have hsymm : e.symm s = e.symm t := congrArg Subtype.val hB
    exact Subtype.ext (e.symm.injOn (htarget s.property) (htarget t.property) hsymm)
  have ht₀I : t₀ ∈ Icc a b := by rcases ht₀ with rfl | rfl <;> simp [hab.le]
  have : Fact (l ≤ r) := ⟨hlr.le⟩
  let c : Icc l r := ⟨e (γ t₀),Ioo_subset_Icc_self hev⟩
  have hgc : g c = t₀ := by
    apply hi (E.symm (B c)).property ht₀I
    have hh := congrArg Subtype.val (E.apply_symm_apply (B c))
    change γ (g c) = γ t₀
    change γ (g c) = e.symm (e (γ t₀)) at hh
    exact hh.trans (e.left_inv he)
  let s : Icc l r := ⟨l,left_mem_Icc.mpr hlr.le⟩
  let t : Icc l r := ⟨r,right_mem_Icc.mpr hlr.le⟩
  have hsc : s < c := hev.1
  have hct : c < t := hev.2
  have hbound (x : Icc l r) : g x ∈ Icc a b := (E.symm (B x)).property
  rcases g.continuous.strictMono_of_inj_boundedOrder' hgi with hm | hm
  · have hs := hm hsc
    have ht := hm hct
    rw [hgc] at hs ht
    rcases ht₀ with h₀ | h₀
    · exact (not_lt_of_ge (hbound s).1) (h₀ ▸ hs)
    · exact (not_lt_of_ge (hbound t).2) (h₀ ▸ ht)
  · have hs := hm hsc
    have ht := hm hct
    rw [hgc] at hs ht
    rcases ht₀ with h₀ | h₀
    · exact (not_lt_of_ge (hbound t).1) (h₀ ▸ ht)
    · exact (not_lt_of_ge (hbound s).2) (h₀ ▸ hs)

end MCWDClassification

