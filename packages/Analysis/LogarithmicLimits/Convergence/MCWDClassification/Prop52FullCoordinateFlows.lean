module
public import MCWDClassification.Prop52RealFundamentalLifts
public import MCWDClassification.Prop52PreimageComponentPeriods
public import MCWDClassification.CoordinateTranslationAutomorphisms
public import MCWDClassification.DiscAutomorphismFixedEquation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Reuse the already proved three-point Möbius rigidity at interior disc
points. This is needed to compare an actual deck correction with the real
translation having the same value on its fundamental segment. -/
theorem prop52_discAut_eq_of_three_values (e f : DiscAut) (a b d : unitDisc)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : e.val a = f.val a) (hb : e.val b = f.val b) (hd : e.val d = f.val d) : e = f := by
  let g : DiscAut := f⁻¹ * e
  have hfix (v : unitDisc) (hv : e.val v = f.val v) : g.val v = v := by
    change f.val.symm (e.val v) = v
    rw [hv]
    exact f.val.symm_apply_apply v
  have hclosed (v : unitDisc) (hv : e.val v = f.val v) :
      discAutClosedSelfMap g (discIntoClosedDisc v) = discIntoClosedDisc v := by
    rw [discAutClosedSelfMap_agrees, hfix v hv]
  have hinj : Injective discIntoClosedDisc := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun w : ClosedDisc => (w : ℂ)) hxy
  have hg : g = 1 := discAut_eq_one_of_three_closed_fixed_points g
    (discIntoClosedDisc a) (discIntoClosedDisc b) (discIntoClosedDisc d)
    (fun h => hab (hinj h)) (fun h => had (hinj h)) (fun h => hbd (hinj h))
    (hclosed a ha) (hclosed b hb) (hclosed d hd)
  exact (inv_mul_eq_one.mp hg).symm

namespace PreferredDiscLift.Prop52FullCoordinateData

/-- Every real translation in the SAME actual full coordinate is a
holomorphic disc automorphism. This reuses the existing coordinate-pullback
construction and the actual inverse full chart. -/
theorem exists_real_shift_automorphism
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (n : ℕ) (s : ℝ) :
    ∃ χ : DiscAut, ∀ a : unitDisc, C.coordinate n (χ.val a) = C.coordinate n a + (s : ℂ) := by
  let e := C.planeChart n
  let Ω := e.target
  have hψ : AnalyticOnNhd ℂ (e.symm : ℂ → ℂ) Ω := by
    apply DifferentiableOn.analyticOnNhd _ e.open_target
    simpa only [e, planeChart, DifferentiableOn.toOpenPartialHomeomorph_target] using
      (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (C.injective n)
  have hmφ : MapsTo (C.coordinate n) (ball (0 : ℂ) 1) Ω := by
    intro a ha
    change C.coordinate n a ∈ e.target
    rw [← C.planeChart_apply n a]
    exact e.map_source (show a ∈ e.source by simpa only [e, planeChart_source] using ha)
  have hmψ : MapsTo (e.symm : ℂ → ℂ) Ω (ball (0 : ℂ) 1) := by
    simpa only [e, planeChart_source] using e.mapsTo_symm
  have hl : ∀ a ∈ ball (0 : ℂ) 1, e.symm (C.coordinate n a) = a := by
    intro a ha
    have h := e.left_inv (show a ∈ e.source by simpa only [e, planeChart_source] using ha)
    simpa only [e, planeChart_apply] using h
  have hr : ∀ w ∈ Ω, C.coordinate n (e.symm w) = w := by
    intro w hw
    simpa only [e, planeChart_apply] using e.right_inv hw
  let χ := coordinateTranslationAut Ω (C.coordinate n) e.symm
    (C.analytic n) hψ hmφ hmψ hl hr (C.domain_add_real n) s
  exact ⟨χ, coordinateTranslationAut_coordinate Ω (C.coordinate n) e.symm
    (C.analytic n) hψ hmφ hmψ hl hr (C.domain_add_real n) s⟩

end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification

