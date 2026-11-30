module
public import MCWDClassification.JordanCurveAxisCharts
public import MCWDClassification.TwoSidedOpenSubspace
public import MCWDClassification.Prop52ComplexJordanSides
public import MCWDClassification.AhlforsChartCrosscutLocation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Bornology Topology
open scoped Topology
namespace MCWDClassification

/-- Retained Jordan axis charts give genuine two-sided plaques inside
any prescribed open neighbourhood of the actual boundary point. -/
theorem exists_jordan_twoSidedPlaque_within {C V : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) {a : ℂ} (ha : a ∈ C)
    (hV : IsOpen V) (haV : a ∈ V) :
    ∃ P : TwoSidedCurvePlaque C a,P.neighborhood ⊆ V := by
  obtain ⟨e,hae,he0,haxis⟩ := exists_jordan_axis_coordinate hC ha
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := ((OpenPartialHomeomorph.ofSet V hV).trans e).trans R.toOpenPartialHomeomorph
  have haq : a ∈ q.source := ⟨⟨haV,hae⟩,mem_univ _⟩
  have hcoord : ∀ z ∈ q.source,z ∈ C ↔ (q z).im = (q a).im := by
    intro z hz
    change z ∈ C ↔ (Complex.I*e z).im = (Complex.I*e a).im
    simpa [Complex.mul_im,he0] using haxis z hz.1.2
  obtain ⟨P,hP⟩ := exists_twoSidedCurvePlaque_of_coordinate q C a haq hcoord
  exact ⟨P,fun z hz => (hP hz).1.1⟩

/-- Every actual Jordan boundary has a nonempty bounded cap, by the
existing checked Jordan inside theorem in the fixed plane coordinates. -/
theorem jordan_filled_cap_nonempty {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    (ComplexApproximation.fill C \ C).Nonempty := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have hc : IsConnected (e ⁻¹' Schoenflies.inside (e '' C)) :=
    e.isConnected_preimage.mpr (jordan_curve_isSeparating
      (hC.image e.continuous.continuousOn e.injective.injOn)).isConnected_inside
  obtain ⟨r,hr⟩ := hc.nonempty
  exact ⟨r,(prop52_complex_boundedSide_plane_inside_iff C r).mpr hr⟩

/-- Removing an actual boundary-attached Jordan cap leaves a preconnected
remainder. The part of its boundary inside U is required to be connected;
for an actual crosscut this is its open arc. Remainder connectivity is a
CONCLUSION, not an input. Existing relative two-sided-curve separation supplies
at most two components; one is on the bounded cap side. -/
theorem isPreconnected_domain_sdiff_filled_jordan_cap {U C : Set ℂ}
    (hU : IsOpen U) (hcU : IsConnected U) (hC : TauCeti.IsJordanCurve C)
    (hUC : IsConnected (U ∩ C)) (hcap : ComplexApproximation.fill C \ C ⊆ U) :
    IsPreconnected (U \ ComplexApproximation.fill C) := by
  let C' : Set U := Subtype.val ⁻¹' C
  let : LocallyConnectedSpace U := hU.locallyConnectedSpace
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hcU.isPreconnected
  have hCclosed : IsClosed C' := hC.isClosed.preimage continuous_subtype_val
  have hCconn : IsConnected C' := by
    constructor
    · obtain ⟨a,haU,haC⟩ := hUC.nonempty
      exact ⟨⟨a,haU⟩,haC⟩
    · apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Subtype.image_preimage_coe]
      exact hUC.isPreconnected
  have hP : ∀ a ∈ C',Nonempty (TwoSidedCurvePlaque C' a) := by
    intro a ha
    obtain ⟨P,hPU⟩ := exists_jordan_twoSidedPlaque_within hC ha hU a.property
    exact ⟨P.on_open_subspace hU a.property hPU⟩
  obtain ⟨r,hrfill,hrC⟩ := jordan_filled_cap_nonempty hC
  let rU : U := ⟨r,hcap ⟨hrfill,hrC⟩⟩
  have havoid {p x : ℂ} (hp : p ∉ ComplexApproximation.fill C)
      (hx : x ∈ connectedComponentIn Cᶜ p) : x ∉ ComplexApproximation.fill C := by
    intro hxfill
    apply hp
    change IsBounded (connectedComponentIn Cᶜ p)
    rw [connectedComponentIn_eq hx]
    exact hxfill
  apply isPreconnected_of_forall_pair
  intro p hp q hq
  let pU : U := ⟨p,hp.1⟩
  let qU : U := ⟨q,hq.1⟩
  have hpC : p ∉ C := fun h => hp.2 (ComplexApproximation.subset_fill C h)
  have hqC : q ∉ C := fun h => hq.2 (ComplexApproximation.subset_fill C h)
  have heq : connectedComponentIn C'ᶜ pU = connectedComponentIn C'ᶜ qU := by
    rcases at_most_two_components_of_two_sided_plaques hCclosed hCconn hP
      pU qU rU hpC hqC hrC with h | h | h
    · exact h
    · have hr : rU ∈ connectedComponentIn C'ᶜ pU := h.symm ▸ mem_connectedComponentIn hrC
      have hrp := subtype_component_compl_maps_into_ambient C U pU hpC ⟨rU,hr,rfl⟩
      exact (havoid hp.2 hrp hrfill).elim
    · have hr : rU ∈ connectedComponentIn C'ᶜ qU := h.symm ▸ mem_connectedComponentIn hrC
      have hrq := subtype_component_compl_maps_into_ambient C U qU hqC ⟨rU,hr,rfl⟩
      exact (havoid hq.2 hrq hrfill).elim
  let D : Set ℂ := Subtype.val '' connectedComponentIn C'ᶜ pU
  refine ⟨D,?_,⟨pU,mem_connectedComponentIn hpC,rfl⟩,
    ⟨qU,heq.symm ▸ mem_connectedComponentIn hqC,rfl⟩,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    refine ⟨y.property,?_⟩
    exact havoid hp.2 (subtype_component_compl_maps_into_ambient C U pU hpC ⟨y,hy,rfl⟩)
  · exact isPreconnected_connectedComponentIn.image (Subtype.val : U → ℂ)
      continuous_subtype_val.continuousOn

end MCWDClassification
