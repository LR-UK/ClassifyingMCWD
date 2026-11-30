module
public import MCWDClassification.JordanFrontierBoundaryCharts
public import MCWDClassification.TopologicalAxisCoordinateGerms
public import MCWDClassification.PolygonalAnalyticArcCharts

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Existing relative Schoenflies gives an actual ambient topological axis
chart at EVERY point of a Jordan curve, including polygon vertices. -/
theorem exists_jordan_axis_coordinate
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {p : ℂ} (hp : p ∈ C) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ C ↔ (e w).re = 0 := by
  obtain ⟨H,hHC,hHp⟩ := exists_jordan_square_coordinate hC hp
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have hEre (x : Plane) : (E.symm x).re = x 0 := by rfl
  have hEq : E.symm (Plane.mk 1 0) = 1 := by rfl
  let V := H ⁻¹' Plane.openSquare (Plane.mk 1 0) (1/2 : ℝ)
  have hV : IsOpen V := (Plane.isOpen_openSquare _ _).preimage H.continuous
  have hpV : p ∈ V := by
    change H p ∈ Plane.openSquare (Plane.mk 1 0) (1/2 : ℝ)
    rw [hHp]
    exact Plane.mem_openSquare_self (by norm_num)
  let F := (H.trans E.symm).trans (Homeomorph.addRight (-1 : ℂ))
  let e := (OpenPartialHomeomorph.ofSet V hV).trans F.toOpenPartialHomeomorph
  refine ⟨e,⟨hpV,mem_univ _⟩,?_,?_⟩
  · change E.symm (H p)+(-1 : ℂ) = 0
    rw [hHp,hEq]
    norm_num
  · intro w hw
    have hwV : H w ∈ Plane.openSquare (Plane.mk 1 0) (1/2 : ℝ) := hw.1
    have hmember : w ∈ C ↔ H w ∈ modelCurve := by
      rw [←hHC]
      exact H.injective.mem_set_image.symm
    have hn := supNorm_eq_first_near_square_edge (by norm_num : (1/2 : ℝ) ≤ 1/2) hwV
    change w ∈ C ↔ (E.symm (H w)+(-1 : ℂ)).re = 0
    rw [hmember]
    change Plane.supNorm (H w) = 1 ↔ _
    rw [hn,Complex.add_re,hEre]
    change (H w) 0 = 1 ↔ (H w) 0 - 1 = 0
    exact sub_eq_zero.symm

/-- The whole finite disjoint Jordan frontier has an axis coordinate at
all its points, with no exclusion of polygon corners. -/
theorem exists_finite_jordan_family_axis_coordinate
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    {p : ℂ} (hp : p ∈ ⋃ C ∈ s, C) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ (⋃ C ∈ s, C) ↔ (e w).re = 0 := by
  obtain ⟨C,hCs,hpC⟩ := mem_iUnion₂.mp hp
  obtain ⟨e,hpe,hzero,haxis⟩ := exists_jordan_axis_coordinate (hJ C hCs) hpC
  apply exists_axis_coordinate_of_eventually_eq e hpe hzero haxis
  have hgerm := finite_disjoint_closed_family_locally_eq_member s
    (fun C hC => (hJ C hC).isCompact.isClosed) hdis hCs hpC
  filter_upwards [hgerm] with w hw
  exact hw.symm

end MCWDClassification
