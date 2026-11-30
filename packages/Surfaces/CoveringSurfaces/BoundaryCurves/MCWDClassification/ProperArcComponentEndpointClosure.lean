module
public import MCWDClassification.AxisPlaquesWithinOpen
public import MCWDClassification.AnalyticPlaquesWithinOpen
@[expose] public section
noncomputable section
open Set Filter Function Topology
open scoped Topology
namespace MCWDClassification

/-- Every actual complementary component of a relatively closed connected
plaqued carrier approaches each endpoint in the closure of that carrier.
The ambient endpoint need not belong to the open source. Relative frontier
identity and physical component transport are derived from actual charts. -/
theorem component_closure_contains_carrier_endpoint
    {Ω P : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hP : IsClosed P)
    (hconn : IsConnected (P ∩ Ω))
    (haxis : ∀ z ∈ P ∩ Ω,∃ q : OpenPartialHomeomorph ℂ ℂ,
      z ∈ q.source ∧ q z = 0 ∧ ∀ w ∈ q.source,w ∈ P ↔ (q w).re = 0)
    {p x : ℂ} (hp : p ∈ closure (P ∩ Ω)) (hx : x ∈ Ω \ P) :
    p ∈ closure (connectedComponentIn (Ω \ P) x) := by
  let R : Set Ω := (Subtype.val : Ω → ℂ) ⁻¹' P
  let F := Ω \ P
  let xS : Ω := ⟨x,hx.1⟩
  let : LocallyConnectedSpace Ω := hΩ.locallyConnectedSpace
  let : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hΩc.isPreconnected
  have hRc : IsClosed R := hP.preimage continuous_subtype_val
  have hRimage : (Subtype.val : Ω → ℂ) '' R = P ∩ Ω := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hw,w.property⟩
    · rintro ⟨hzP,hzΩ⟩
      exact ⟨⟨z,hzΩ⟩,hzP,rfl⟩
  have hRconn : IsConnected R := by
    have him : IsConnected ((Subtype.val : Ω → ℂ) '' R) := hRimage.symm ▸ hconn
    refine ⟨?_,IsInducing.subtypeVal.isPreconnected_image.mp him.isPreconnected⟩
    obtain ⟨z,w,hw,_⟩ := him.nonempty
    exact ⟨w,hw⟩
  have hRP : ∀ z ∈ R,Nonempty (TwoSidedCurvePlaque R z) := by
    intro z hz
    obtain ⟨q,hzq,hq0,hqa⟩ := haxis z ⟨hz,z.property⟩
    obtain ⟨A,hAΩ⟩ := exists_twoSidedCurvePlaque_axis_within_open q hzq hq0 hqa hΩ z.property
    exact ⟨A.on_open_subspace hΩ z.property hAΩ⟩
  have hxR : xS ∉ R := hx.2
  have hfront := frontier_component_eq_of_two_sided_plaques hRc hRconn hRP hxR
  have hpre : (Subtype.val : Ω → ℂ) ⁻¹' F = Rᶜ := by
    ext z
    change (z.val ∈ Ω ∧ z.val ∉ P) ↔ z.val ∉ P
    exact and_iff_right z.property
  have himage : (Subtype.val : Ω → ℂ) '' connectedComponentIn Rᶜ xS =
      connectedComponentIn F x := by
    rw [←hpre]
    exact image_subtype_connectedComponentIn sdiff_subset hx
  have hsub : P ∩ Ω ⊆ closure (connectedComponentIn F x) := by
    intro z hz
    let zS : Ω := ⟨z,hz.2⟩
    have hzR : zS ∈ R := hz.1
    have hzfront : zS ∈ frontier (connectedComponentIn Rᶜ xS) := hfront.symm ▸ hzR
    have hh := mem_closure_image continuous_subtype_val.continuousAt (frontier_subset_closure hzfront)
    rwa [himage] at hh
  have hh := closure_mono hsub hp
  simpa only [closure_closure] using hh

end MCWDClassification

