module
public import MCWDClassification.Prop52OrderedJordanAnnulus
public import MCWDClassification.Prop52JordanRadialEnclosures
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set Function Metric Schoenflies
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The filled hull of a Jordan curve is connected, by the existing Jordan
inside theorem and the proved complex-plane bounded-side identification. -/
theorem prop52_jordan_filledHull_connected
    {I : Set ℂ} (hI : TauCeti.IsJordanCurve I) : IsConnected (TauCeti.filledHull I) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have he : prop52BoundedSide I = e ⁻¹' inside (e '' I) := by
    ext z
    exact prop52_complex_boundedSide_plane_inside_iff I z
  have hside : IsConnected (prop52BoundedSide I) := by
    rw [he]
    exact e.isConnected_preimage.mpr (jordan_curve_isSeparating
      (hI.image e.continuous.continuousOn e.injective.injOn)).isConnected_inside
  rw [←prop52_closure_jordan_boundedSide hI]
  exact hside.closure

/-- A collar point inside the fixed inner ball of its marked outer curve
selects the correct one of the two Jordan-cell orders. -/
theorem prop52_jordan_collar_order_of_small_point
    {U I O : Set ℂ} (m : ℝ) (hm : 0 < m)
    (h0O : (0 : ℂ) ∈ prop52BoundedSide O)
    (hObound : ∀ z ∈ O, m ≤ ‖z‖)
    (hcell : U = prop52BoundedSide O \ TauCeti.filledHull I ∨
      U = prop52BoundedSide I \ TauCeti.filledHull O)
    (hsmall : ∃ z ∈ U, ‖z‖ < m) :
    U = prop52BoundedSide O \ TauCeti.filledHull I := by
  rcases hcell with h | h
  · exact h
  · obtain ⟨z,hz,hzm⟩ := hsmall
    have hball := prop52_ball_subset_boundedSide_of_curve_norm_ge O m hm h0O hObound
    rw [h] at hz
    exact False.elim (hz.2 (hball (mem_ball_zero_iff.mpr hzm)).1)

/-- A centred round subannulus inside the correctly ordered cell forces
the WHOLE actual inner boundary into its inner-radius disc. Connectedness of
the Jordan filled hull and the intermediate value theorem prove this. -/
theorem prop52_inner_curve_bound_of_round_subannulus
    {U I O : Set ℂ} (hI : TauCeti.IsJordanCurve I)
    (hcell : U = prop52BoundedSide O \ TauCeti.filledHull I)
    (h0I : (0 : ℂ) ∈ prop52BoundedSide I)
    (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    (hround : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} ⊆ U) :
    ∀ z ∈ I, ‖z‖ ≤ r := by
  intro z hz
  by_contra hh
  have hrz : r < ‖z‖ := lt_of_not_ge hh
  obtain ⟨ρ,hrρ,hρ⟩ := exists_between (lt_min hrs hrz)
  have hρs : ρ < s := hρ.trans_le (min_le_left _ _)
  have hρz : ρ < ‖z‖ := hρ.trans_le (min_le_right _ _)
  have hIV := (prop52_jordan_filledHull_connected hI).isPreconnected.intermediate_value
    h0I.1 (TauCeti.subset_filledHull hz) continuous_norm.continuousOn
  obtain ⟨w,hw,hwn⟩ := hIV ⟨by simpa only [norm_zero] using (hr.trans hrρ).le,hρz.le⟩
  change ‖w‖ = ρ at hwn
  have hwU := hround (show w ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} by
    rw [mem_ofPred_eq,hwn]
    exact ⟨hrρ,hρs⟩)
  rw [hcell] at hwU
  exact hwU.2 hw

/-- The extracted centred annulus extends to the fixed inner ball of the
actual outer curve, with EXACTLY the same inner radius. This is the connector
to the single maximal round component and manuscript minimum radius. -/
theorem prop52_round_subannulus_extends_to_outer_inner_radius
    {U I O : Set ℂ} (hI : TauCeti.IsJordanCurve I)
    (hcell : U = prop52BoundedSide O \ TauCeti.filledHull I)
    (h0I : (0 : ℂ) ∈ prop52BoundedSide I) (h0O : (0 : ℂ) ∈ prop52BoundedSide O)
    (r s m : ℝ) (hr : 0 < r) (hrs : r < s) (hm : 0 < m)
    (hObound : ∀ z ∈ O, m ≤ ‖z‖)
    (hround : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} ⊆ U) :
    (∀ z ∈ I, ‖z‖ ≤ r) ∧ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < m} ⊆ U := by
  have hIb := prop52_inner_curve_bound_of_round_subannulus hI hcell h0I r s hr hrs hround
  refine ⟨hIb,?_⟩
  intro z hz
  rw [hcell]
  refine ⟨prop52_ball_subset_boundedSide_of_curve_norm_ge O m hm h0O hObound
    (mem_ball_zero_iff.mpr hz.2),?_⟩
  intro hzI
  have hbound := prop52_filledHull_subset_closedBall_of_norm_le hI.isConnected.nonempty r hIb hzI
  exact (not_le_of_gt hz.1) (mem_closedBall_zero_iff.mp hbound)
end MCWDClassification
