module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold Topology

namespace MCWDClassification

/-- An invertible complex-linear map has positive real determinant. -/
theorem complexLinearEquiv_real_det_pos (A : ℂ ≃ₗ[ℂ] ℂ) :
    0 < (A.toLinearMap.restrictScalars ℝ).det := by
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr A.isUnit_det'.ne_zero

/-- A holomorphic chart change with holomorphic inverse preserves the
real orientation. Both differentiability assumptions concern the actual map. -/
theorem complexOpenPartialHomeomorph_real_det_pos
    (e : OpenPartialHomeomorph ℂ ℂ) (a : ℂ) (ha : a ∈ e.source)
    (he : DifferentiableAt ℂ e a) (he' : DifferentiableAt ℂ e.symm (e a)) :
    0 < (fderiv ℝ e a).toLinearMap.det := by
  let D := fderiv ℂ e a
  let D' := fderiv ℂ e.symm (e a)
  have hleft : D'.comp D = ContinuousLinearMap.id ℂ ℂ := by
    calc
      D'.comp D = fderiv ℂ (e.symm ∘ e) a := (fderiv_comp a he' he).symm
      _ = fderiv ℂ (id : ℂ → ℂ) a :=
        Filter.EventuallyEq.fderiv_eq (e.eventually_left_inverse ha)
      _ = ContinuousLinearMap.id ℂ ℂ := fderiv_id
  have hright : D.comp D' = ContinuousLinearMap.id ℂ ℂ := by
    have he0 : DifferentiableAt ℂ e (e.symm (e a)) := by rwa [e.left_inv ha]
    calc
      D.comp D' = (fderiv ℂ e (e.symm (e a))).comp D' := by rw [e.left_inv ha]
      _ = fderiv ℂ (e ∘ e.symm) (e a) := (fderiv_comp (e a) he0 he').symm
      _ = fderiv ℂ (id : ℂ → ℂ) (e a) :=
        Filter.EventuallyEq.fderiv_eq (e.eventually_right_inverse (e.map_source ha))
      _ = ContinuousLinearMap.id ℂ ℂ := fderiv_id
  let A := ContinuousLinearEquiv.equivOfInverse' D D' hright hleft
  rw [he.fderiv_restrictScalars (𝕜 := ℝ)]
  exact complexLinearEquiv_real_det_pos A.toLinearEquiv

/-- An actual complex coordinate transition is complex differentiable
at every point in its overlap. -/
theorem complex_chart_transition_differentiableAt
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (x y p : X) (hx : p ∈ (chartAt ℂ x).source) (hy : p ∈ (chartAt ℂ y).source) :
    DifferentiableAt ℂ ((chartAt ℂ y) ∘ (chartAt ℂ x).symm) (chartAt ℂ x p) := by
  have hd : HasFDerivAt ((chartAt ℂ y) ∘ (chartAt ℂ x).symm)
      (tangentCoordChange 𝓘(ℂ) x y p) (chartAt ℂ x p) := by
    simpa only [mfld_simps,hasFDerivWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := x) (y := y) (z := p)
        ⟨by simpa only [extChartAt_source] using hx,
          by simpa only [extChartAt_source] using hy⟩)
  exact hd.differentiableAt

/-- Transition functions of the given Riemann-surface atlas have positive
real determinant. This uses the complex manifold structure on the original
surface, not a differentiable structure on any attached caps. -/
theorem complex_chart_transition_real_det_pos
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (x y p : X) (hx : p ∈ (chartAt ℂ x).source) (hy : p ∈ (chartAt ℂ y).source) :
    0 < (fderiv ℝ ((chartAt ℂ y) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x p)).toLinearMap.det := by
  let e := chartAt ℂ x
  let f := chartAt ℂ y
  let g := e.symm.trans f
  have hga : e p ∈ g.source := by
    change e p ∈ e.target ∧ e.symm (e p) ∈ f.source
    exact ⟨e.map_source hx,by rwa [e.left_inv hx]⟩
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hd : DifferentiableAt ℂ g (e p) :=
    complex_chart_transition_differentiableAt x y p hx hy
  have hd' : DifferentiableAt ℂ g.symm (g (e p)) := by
    rw [hgp]
    exact complex_chart_transition_differentiableAt y x p hy hx
  exact complexOpenPartialHomeomorph_real_det_pos g (e p) hga
    hd hd'

end MCWDClassification
#print axioms MCWDClassification.complexLinearEquiv_real_det_pos
#print axioms MCWDClassification.complexOpenPartialHomeomorph_real_det_pos
#print axioms MCWDClassification.complex_chart_transition_real_det_pos

#print axioms MCWDClassification.complex_chart_transition_differentiableAt
