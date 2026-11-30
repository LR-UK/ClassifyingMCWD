module
public import MCWDClassification.OnePointClosedConnected
public import MCWDClassification.BoundedJordanDomainCell
public import MCWDClassification.SphereConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification

/-- The closed unbounded Jordan side is exactly the complement of its
bounded open side. -/
theorem closure_jordan_outside_eq_compl_inside {C : Set Plane}
    (hC : TauCeti.IsJordanCurve C) : closure (outside C) = (inside C)ᶜ := by
  have hc := jordan_curve_isSeparating hC
  rw [(IsRegionOf.outside C).closure_eq hc]
  ext x
  constructor
  · rintro (hxo | hxC) hxi
    · exact disjoint_left.mp disjoint_inside_outside hxi hxo
    · exact hxi.1 hxC
  · intro hxi
    by_cases hxC : x ∈ C
    · exact Or.inr hxC
    · have hx : x ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hxC
      exact Or.inl (hx.resolve_left hxi)

/-- The actual sphere complement consists of the finite complementary
points together with infinity. -/
theorem sphereComplement_eq_insert_infty_image_compl (U : Set ℂ) :
    sphereComplement U = insert (∞ : OnePoint ℂ) (((↑) : ℂ → OnePoint ℂ) '' Uᶜ) := by
  ext q
  induction q using OnePoint.rec with
  | infty => simp [sphereComplement]
  | coe z => simp [sphereComplement]

/-- The outer complementary sphere region of an actual Jordan interior
is closed and connected, with infinity retained explicitly. -/
theorem sphereComplement_jordan_inside_closed_connected
    (e : Plane ≃ₜ ℂ) {C : Set Plane} (hC : TauCeti.IsJordanCurve C) :
    IsClosed (sphereComplement (e '' inside C)) ∧
      IsConnected (sphereComplement (e '' inside C)) := by
  have hc := jordan_curve_isSeparating hC
  let F := e '' closure (outside C)
  have hF : IsClosed F := e.isClosedMap _ isClosed_closure
  have hFc : IsConnected F := hc.isConnected_outside.closure.image e e.continuous.continuousOn
  have hFn : ¬ IsCompact F := by
    intro h
    have hcompact : IsCompact (closure (outside C)) := by
      simpa only [F, image_image, e.symm_apply_apply, image_id'] using h.image e.symm.continuous
    exact hc.not_isBounded_outside (hcompact.isBounded.subset subset_closure)
  have hside : (e '' inside C)ᶜ = F := by
    rw [← e.image_compl, ← closure_jordan_outside_eq_compl_inside hC]
  rw [sphereComplement_eq_insert_infty_image_compl, hside]
  exact isClosed_isConnected_onePoint_closed_noncompact hF hFc hFn

end MCWDClassification
