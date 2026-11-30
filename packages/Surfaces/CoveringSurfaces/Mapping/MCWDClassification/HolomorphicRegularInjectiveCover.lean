module
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The actual noncritical part of an open holomorphic source has a
countable open injective cover. Local injectivity is the existing complex
inverse-function theorem; Lindelof supplies the countable family. No
countable inverse-atlas hypothesis is introduced. -/
theorem exists_countable_injective_open_cover_of_holomorphic_regular_set
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∃ Q : Set (TopologicalSpace.Opens ℂ), Q.Countable ∧
      (⋃ q ∈ Q, (q : Set ℂ)) = {z ∈ U | deriv f z ≠ 0} ∧
      ∀ q ∈ Q, InjOn f q := by
  classical
  let P : Set ℂ := {z ∈ U | deriv f z ≠ 0}
  have hlocal (x : P) : ∃ O : TopologicalSpace.Opens ℂ,
      (x : ℂ) ∈ O ∧ (O : Set ℂ) ⊆ P ∧ InjOn f O := by
    obtain ⟨V,hV,hVi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (hf.analyticAt (hU.mem_nhds x.property.1))).mpr x.property.2
    obtain ⟨W,hWsub,hWo,hxW⟩ := mem_nhds_iff.mp (inter_mem hV (hU.mem_nhds x.property.1))
    have hWi : InjOn f W := hVi.mono (hWsub.trans inter_subset_left)
    refine ⟨⟨W,hWo⟩,hxW,?_,hWi⟩
    intro z hz
    have hzU := (hWsub hz).2
    exact ⟨hzU,TauCeti.deriv_ne_zero_of_injOn (hf.mono (hWsub.trans inter_subset_right)) hWo hWi hz⟩
  choose O hxO hOP hOi using hlocal
  have hcover : P ⊆ ⋃ x : P, (O x : Set ℂ) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,hxO ⟨z,hz⟩⟩
  obtain ⟨t,ht,htcover⟩ := (HereditarilyLindelofSpace.isLindelof P).elim_countable_subcover
    (fun x : P => (O x : Set ℂ)) (fun x => (O x).isOpen) hcover
  refine ⟨O '' t,ht.image O,?_,?_⟩
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
      obtain ⟨x,_,rfl⟩ := hq
      exact hOP x hzq
    · intro z hz
      obtain ⟨x,hxt,hzx⟩ := mem_iUnion₂.mp (htcover hz)
      exact mem_iUnion₂.mpr ⟨O x,mem_image_of_mem O hxt,hzx⟩
  · rintro q ⟨x,_,rfl⟩
    exact hOi x
end MCWDClassification