module
public import MCWDClassification.PreArcComplexInteriorAxes
public import MCWDClassification.PreArcComplexUnitEmbedding
public import MCWDClassification.ProperArcComponentEndpointClosure
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies Topology
open scoped Topology
namespace MCWDClassification

/-- EVERY actual component of the complement of the original proper
polygonal crosscut approaches its first endpoint. Relative connectedness,
all interior corner charts and actual endpoint closure are DERIVED from
the original PreArc and ordinary proper-crosscut geometry. -/
theorem polygonal_crosscut_component_approaches_endpoint
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    {m : ℕ} (B : PreArc m)
    (hpnot : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0) ∉ Ω)
    (hqnot : EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1)) ∉ Ω)
    (hinside : (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier) \
      {EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0),
        EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (m+1))} ⊆ Ω)
    {x : ℂ} (hx : x ∈ Ω \ (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier)) :
    EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0) ∈
      closure (connectedComponentIn (Ω \ (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier)) x) := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P := H ⁻¹' B.carrier
  let p := H.symm (B.vertex 0)
  let q := H.symm (B.vertex (m+1))
  obtain ⟨k,D,hcar,h0,h1⟩ := PreArc.exists_polyArc m B
  have harc : IsArcBetween B.carrier (B.vertex 0) (B.vertex (m+1)) := by
    have hh := D.isArcBetween_carrier
    rwa [hcar,h0,h1] at hh
  have hback : H.symm '' B.carrier = P := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change H (H.symm w) ∈ B.carrier
      simpa only [H.apply_symm_apply] using hw
    · intro hz
      exact ⟨H z,hz,H.symm_apply_apply z⟩
  have hdiff : H.symm '' (B.carrier \ {B.vertex 0,B.vertex (m+1)}) = P \ {p,q} := by
    rw [image_sdiff H.symm.injective,hback,image_pair]
  have hintEq : P ∩ Ω = P \ {p,q} := by
    ext z
    constructor
    · rintro ⟨hzP,hzΩ⟩
      refine ⟨hzP,?_⟩
      rintro (rfl | rfl)
      · exact hpnot hzΩ
      · exact hqnot hzΩ
    · intro hz
      exact ⟨hz.1,hinside hz⟩
  have hconn : IsConnected (P ∩ Ω) := by
    rw [hintEq,←hdiff]
    exact harc.isConnected_diff.image H.symm H.symm.continuous.continuousOn
  have hpcl : p ∈ closure (P ∩ Ω) := by
    have hh := mem_closure_image H.symm.continuous.continuousAt harc.left_mem_closure_diff
    rwa [hdiff,←hintEq] at hh
  obtain ⟨δ,hδc,_,hδimage,_,_⟩ := preArc_complex_unit_embedding B
  have hδP : δ '' Icc 0 1 = P := hδimage
  have hPc : IsClosed P := (show IsCompact P from hδP ▸ isCompact_Icc.image_of_continuousOn hδc).isClosed
  have haxis : ∀ z ∈ P ∩ Ω,∃ e : OpenPartialHomeomorph ℂ ℂ,
      z ∈ e.source ∧ e z = 0 ∧ ∀ w ∈ e.source,w ∈ P ↔ (e w).re = 0 := by
    intro z hz
    have hzEnds : z ∉ ({p,q} : Set ℂ) := (hintEq ▸ hz).2
    exact preArc_complex_axis_away_endpoints B hz.1 hzEnds
  exact component_closure_contains_carrier_endpoint hΩ hΩc hPc hconn haxis hpcl hx

end MCWDClassification
