module
public import MCWDClassification.AhlforsPolygonalFiniteMetricAtlas
public import MCWDClassification.AhlforsChartCrosscutLocation

@[expose] public section
noncomputable section
open Set Metric Bornology
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- A set wholly in the strict upper half-plane has its actual filled hull
there too. Every point on or below the axis has a downward escaping ray in
the complement, by the existing filling criterion. -/
theorem fill_subset_strict_upper_halfPlane {C : Set ℂ}
    (hC : ∀ z ∈ C,0 < z.im) :
    ComplexApproximation.fill C ⊆ {z : ℂ | 0 < z.im} := by
  intro z hz
  by_contra hn
  have hi : z.im ≤ 0 := le_of_not_gt hn
  apply ComplexApproximation.not_isBounded_component_of_affine_ray
    (E := Cᶜ) (z := z) (v := -Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) ?_ hz
  intro t ht hm
  have hh := hC _ hm
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.neg_im,
    Complex.I_im,Complex.ofReal_im,Complex.neg_re,Complex.I_re] at hh
  nlinarith

/-- Actual occupied chart windows preserve location of the filled hull of
a curve wholly in U, once the existing ball bound places the fill in that
window. No Jordan cap-location conclusion is an input. -/
theorem filled_curve_subset_domain_in_occupied_window {U V C : Set ℂ}
    (e : ℂ ≃ₜ ℂ) (hCU : C ⊆ U) (hfillV : ComplexApproximation.fill C ⊆ V)
    (hside : ∀ z ∈ V,z ∈ U ↔ 0 < (e z).im) :
    ComplexApproximation.fill C ⊆ U := by
  have himage : ∀ w ∈ e '' C,0 < w.im := by
    rintro w ⟨z,hz,rfl⟩
    exact (hside z (hfillV (ComplexApproximation.subset_fill C hz))).mp (hCU hz)
  intro z hz
  exact (hside z (hfillV hz)).mpr (fill_subset_strict_upper_halfPlane himage
    ((ComplexApproximation.mem_fill_image_homeomorph_iff e C z).mpr hz))

/-- A fixed bounded polygonal target has a uniform scale at which the
actual fill of every interior curve stays in U. Compact closure is covered
by U itself and the actual finite occupied boundary charts. Thus both
interior loops and loops close to the boundary are handled without an
assumed fill-location or uniform neighbourhood certificate. -/
theorem finite_jordan_polygon_uniform_small_fills
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ρ : ℝ,0 < ρ ∧ ∀ (C : Set ℂ) (p : ℂ) (L : ℝ),
      C ⊆ U → p ∈ C → L < ρ → C ⊆ closedBall p L →
      ComplexApproximation.fill C ⊆ U := by
  classical
  obtain ⟨T,K,K',e,V,δ,_,_,hδ,hcharts,hcover⟩ :=
    finite_jordan_polygon_exists_uniform_metric_atlas hU hcU s hJ hdis hfront hpoly
  let W : Option ↥T → Set ℂ := fun i => match i with
    | none => U
    | some i => V i.val
  have hW : ∀ i,IsOpen (W i) := by
    intro i
    cases i with
    | none => exact hU
    | some i => exact (hcharts i.val i.property).2.2.1
  have hWcover : closure U ⊆ ⋃ i,W i := by
    intro p hp
    by_cases hpU : p ∈ U
    · exact mem_iUnion.mpr ⟨none,hpU⟩
    have hpF : p ∈ frontier U := ⟨hp,by simpa only [hU.interior_eq] using hpU⟩
    obtain ⟨i,hi,hball⟩ := hcover p hpF
    exact mem_iUnion.mpr ⟨some ⟨i,hi⟩,hball (mem_ball_self hδ)⟩
  obtain ⟨ρ,hρ,hρcover⟩ := lebesgue_number_lemma_of_metric hbU.isCompact_closure hW hWcover
  refine ⟨ρ,hρ,?_⟩
  intro C p L hCU hpC hL hball
  obtain ⟨i,hi⟩ := hρcover p (subset_closure (hCU hpC))
  have hfillW : ComplexApproximation.fill C ⊆ W i := by
    intro z hz
    exact hi (mem_ball.mpr ((mem_closedBall.mp
      (fill_subset_closedBall_of_subset hball hz)).trans_lt hL))
  cases i with
  | none => exact hfillW
  | some i =>
    exact filled_curve_subset_domain_in_occupied_window (e i.val) hCU hfillW
      (hcharts i.val i.property).2.2.2.2

end MCWDClassification
