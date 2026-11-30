module
public import MCWDClassification.NoncriticalSegmentNoJordanCurve
public import Mathlib.Topology.Maps.Proper.Basic
@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- The same no-cycle obstruction for ANY actual embedded target interval,
including polygonal crosscuts with interior corners. The inverse target
parameter is constructed from the genuine compact injective interval map;
no affine target shape or regularity of its corners is assumed. -/
theorem not_isJordanCurve_of_noncritical_map_to_embedded_interval
    {f : ℂ → ℂ} {S : Set ℂ}
    (γ : ℝ → ℂ) (a b : ℝ) (hcγ : ContinuousOn γ (Icc a b))
    (hiγ : InjOn γ (Icc a b))
    (hf : ∀ p ∈ S,AnalyticAt ℂ f p) (hd : ∀ p ∈ S,deriv f p ≠ 0)
    (himage : MapsTo f S (γ '' Icc a b)) : ¬ TauCeti.IsJordanCurve S := by
  intro hS
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let : Nonempty S := hS.isConnected.nonempty.to_subtype
  let F : Icc a b → ℂ := fun t => γ t
  have hFc : Continuous F := hcγ.domRestrict
  have hFi : Injective F := fun s t hst => Subtype.ext (hiγ s.property t.property hst)
  let E : Icc a b ≃ₜ range F := (hFc.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  have hmem (p : S) : f p ∈ range F := by
    obtain ⟨t,ht,hft⟩ := himage p.property
    exact ⟨⟨t,ht⟩,hft⟩
  have hfc : Continuous (fun p : S => f p) :=
    (show ContinuousOn f S from fun p hp => (hf p hp).continuousAt.continuousWithinAt).domRestrict
  let B : C(S,range F) := ⟨fun p => ⟨f p,hmem p⟩,hfc.subtype_mk _⟩
  let φ : C(S,ℝ) := ⟨fun p => (E.symm (B p) : ℝ),
    continuous_subtype_val.comp (E.symm.continuous.comp B.continuous)⟩
  have hloc (p : S) : ∃ U : Set S,IsOpen U ∧ p ∈ U ∧ InjOn φ U := by
    obtain ⟨V,hV,hVi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf p p.property)).mpr
      (hd p p.property)
    obtain ⟨O,hOV,hO,hpO⟩ := mem_nhds_iff.mp hV
    refine ⟨(Subtype.val : S → ℂ) ⁻¹' O,hO.preimage continuous_subtype_val,hpO,?_⟩
    intro x hx y hy hxy
    have heq : E.symm (B x) = E.symm (B y) := Subtype.ext hxy
    have hB := E.symm.injective heq
    exact Subtype.ext (hVi (hOV hx) (hOV hy) (congrArg Subtype.val hB))
  exact compact_real_chart_not_continuous_locally_injective_real
    (jordan_carrier_subtype_real_charts hS) φ φ.continuous hloc

end MCWDClassification
