module
public import MCWDClassification.RegularOpenAxisSide
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Two actual ambient charts straightening the SAME edge germ have
occupied sides that agree or are opposite. Side alignment is DERIVED from
the shared axis germ and the genuine exterior half-plane, not assumed. -/
theorem exists_side_alignment_of_common_axis_germ
    (e t : OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hpe : p ∈ e.source) (hpt : p ∈ t.source) (he0 : e p = 0) (ht0 : t p = 0)
    (hgerm : ∀ᶠ w in 𝓝 p,(t w).re = 0 ↔ (e w).re = 0) :
    ∃ V : Set ℂ,IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∩ t.source ∧
      ((∀ w ∈ V,(t w).re < 0 ↔ (e w).re < 0) ∨
       (∀ w ∈ V,(t w).re < 0 ↔ 0 < (e w).re)) := by
  let W : Set ℂ := t.source ∩ t ⁻¹' {z : ℂ | z.re < 0}
  have hW : IsOpen W := t.isOpen_inter_preimage (isOpen_lt Complex.continuous_re continuous_const)
  have hside : ∀ w ∈ t.source,w ∈ W ↔ (t w).re < 0 :=
    fun w hw => and_iff_right hw
  have himage : t.IsImage W {z : ℂ | z.re < 0} := fun _ hw => (hside _ hw).symm
  have htfront : ∀ w ∈ t.source,w ∈ frontier W ↔ (t w).re = 0 := by
    have hh := himage.frontier
    rw [Complex.frontier_setOfPred_re_lt] at hh
    intro w hw
    exact (hh.apply_mem_iff hw).symm
  have hex := not_mem_interior_closure_of_open_halfplane_chart t hpt ht0 hside
  obtain ⟨A,hA,hAo,hpA⟩ := mem_nhds_iff.mp hgerm
  let c := e.restr (t.source ∩ A)
  have hcs : c.source = e.source ∩ (t.source ∩ A) :=
    e.restr_source' _ (t.open_source.inter hAo)
  have hpc : p ∈ c.source := hcs.symm ▸ ⟨hpe,hpt,hpA⟩
  have hcf : ∀ w ∈ c.source,w ∈ frontier W ↔ (c w).re = 0 := by
    intro w hw
    rw [hcs] at hw
    exact (htfront w hw.2.1).trans (hA hw.2.2)
  obtain ⟨V,hVo,hpV,hVc,hleft|hright⟩ :=
    exists_one_sided_neighbourhood_of_frontier_axis hW c p hpc (by change (e p).re = 0; rw [he0]; rfl) hcf hex
  · refine ⟨V,hVo,hpV,(fun w hw => ⟨(hcs ▸ hVc hw).1,(hcs ▸ hVc hw).2.1⟩),Or.inl ?_⟩
    intro w hw
    exact (hside w (hcs ▸ hVc hw).2.1).symm.trans (hleft w hw)
  · refine ⟨V,hVo,hpV,(fun w hw => ⟨(hcs ▸ hVc hw).1,(hcs ▸ hVc hw).2.1⟩),Or.inr ?_⟩
    intro w hw
    exact (hside w (hcs ▸ hVc hw).2.1).symm.trans (hright w hw)

/-- A FINITE named branch family sharing an actual regular edge germ has
ONE common neighbourhood and DERIVED agree/opposite side labels. Separate
branch names are retained, including opposing occupied sides. -/
theorem exists_finite_side_alignment_of_common_axis_germs {β : Type*} [Fintype β]
    (e : OpenPartialHomeomorph ℂ ℂ) (t : β → OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hpe : p ∈ e.source) (he0 : e p = 0)
    (hpt : ∀ i,p ∈ (t i).source) (ht0 : ∀ i,t i p = 0)
    (hgerm : ∀ i,∀ᶠ w in 𝓝 p,(t i w).re = 0 ↔ (e w).re = 0) :
    ∃ (V : Set ℂ) (σ : β → Bool),IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
      (∀ i,V ⊆ (t i).source) ∧
      ∀ i,∀ w ∈ V,(t i w).re < 0 ↔ if σ i then (e w).re < 0 else 0 < (e w).re := by
  classical
  have hex (i : β) : ∃ (A : Set ℂ) (b : Bool),IsOpen A ∧ p ∈ A ∧
      A ⊆ e.source ∩ (t i).source ∧
      ∀ w ∈ A,(t i w).re < 0 ↔ if b then (e w).re < 0 else 0 < (e w).re := by
    obtain ⟨A,hAo,hpA,hsub,hleft|hright⟩ :=
      exists_side_alignment_of_common_axis_germ e (t i) p hpe (hpt i) he0 (ht0 i) (hgerm i)
    · exact ⟨A,true,hAo,hpA,hsub,hleft⟩
    · exact ⟨A,false,hAo,hpA,hsub,hright⟩
  choose A σ hAo hpA hsub halign using hex
  let V := e.source ∩ ⋂ i : β,A i
  refine ⟨V,σ,e.open_source.inter (isOpen_iInter_of_finite hAo),
    ⟨hpe,mem_iInter.mpr hpA⟩,inter_subset_left,?_,?_⟩
  · intro i w hw
    exact (hsub i (mem_iInter.mp hw.2 i)).2
  · intro i w hw
    exact halign i w (mem_iInter.mp hw.2 i)
end MCWDClassification

