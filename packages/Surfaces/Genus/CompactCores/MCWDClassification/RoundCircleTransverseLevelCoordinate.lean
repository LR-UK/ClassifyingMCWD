module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.RoundDiscHalfPlaneCoordinate
public import MCWDClassification.TransverseTwoFunctionChart
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- At a regular intersection with a round circle, straighten the disc
side and an actual real analytic level function simultaneously.
Regularity is stated along the original circle parametrization, as in
the finite chart-circle selection; no inverse-coordinate regularity or
corner chart is assumed. -/
theorem exists_round_circle_transverse_level_coordinate
    (c p : ℂ) (r θ : ℝ) (hr : 0 < r)
    (hp : p ∈ sphere c r) (hθ : circleMap c r θ = p)
    (g : ℂ → ℝ) (hg : AnalyticAt ℝ g p) (hg0 : g p = 0)
    (hreg : deriv (fun t : ℝ => g (circleMap c r t)) θ ≠ 0) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ, p ∈ q.source ∧ q p = 0 ∧
      ∀ z ∈ q.source,
        (z ∈ ball c r ↔ 0 < (q z).re) ∧ (q z).im = g z := by
  obtain ⟨e, hpe, hep, he, hei, hside⟩ :=
    exists_round_disc_halfplane_coordinate c p r hr hp
  let P := circleMap c r
  let Q := fun t : ℝ => e (P t)
  have hP : HasDerivAt P (circleMap 0 r θ * I) θ := hasDerivAt_circleMap c r θ
  have hPsource : ∀ᶠ t in 𝓝 θ, P t ∈ e.source :=
    hP.continuousAt (by simpa only [P, hθ] using e.open_source.mem_nhds hpe)
  have hQpoint : Q θ = 0 := by simpa only [Q, P, hθ] using hep
  have heAt : AnalyticAt ℝ e p := (he p hpe).restrictScalars
  let v := (fderiv ℝ e p) (circleMap 0 r θ * I)
  have hQ : HasDerivAt Q v θ := by
    have heF : HasFDerivAt e (fderiv ℝ e p) (P θ) := by
      simpa only [P, hθ] using heAt.differentiableAt.hasFDerivAt
    exact heF.comp_hasDerivAt θ hP
  have hvre : v.re = 0 := by
    have hQre : HasDerivAt (fun t : ℝ => (Q t).re) v.re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hQ
    have hz : (fun t : ℝ => (Q t).re) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
      filter_upwards [hPsource] with t ht
      exact (hside (P t) ht).2.2.mp (circleMap_mem_sphere c hr.le t)
    exact hQre.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hz)
  have he0 : (0 : ℂ) ∈ e.target := hep ▸ e.map_source hpe
  have hei0 : e.symm 0 = p := by rw [← hep]; exact e.left_inv hpe
  let G := fun w : ℂ => g (e.symm w)
  have hG : AnalyticAt ℝ G 0 := by
    exact (hei0.symm ▸ hg).comp ((hei 0 he0).restrictScalars)
  let D := fderiv ℝ G 0
  have hGstrict : HasStrictFDerivAt G D 0 := hG.hasStrictFDerivAt
  have hDI : D I ≠ 0 := by
    have hGc : HasDerivAt (fun t : ℝ => G (Q t)) (D v) θ := by
      have hGQ : HasFDerivAt G D (Q θ) := by
        rw [hQpoint]
        exact hGstrict.hasFDerivAt
      exact hGQ.comp_hasDerivAt θ hQ
    have hEq : (fun t : ℝ => g (P t)) =ᶠ[𝓝 θ] fun t => G (Q t) := by
      filter_upwards [hPsource] with t ht
      simp only [G, Q, e.left_inv ht]
    have hgp : HasDerivAt (fun t : ℝ => g (P t)) (D v) θ :=
      hGc.congr_of_eventuallyEq hEq
    intro hz
    apply hreg
    rw [hgp.deriv]
    have hv : v = v.im • I := by
      apply Complex.ext <;> simp [hvre]
    rw [hv, map_smul, hz, smul_zero]
  obtain ⟨d, hd0, hdf⟩ := exists_transverse_two_function_chart G 0 D hGstrict hDI
  let q := e.trans d
  have hq (z : ℂ) : q z = (⟨(e z).re, G (e z)⟩ : ℂ) := congrFun hdf (e z)
  refine ⟨q, ⟨hpe, by change e p ∈ d.source; rw [hep]; exact hd0⟩, ?_, ?_⟩
  · rw [hq, hep]
    apply Complex.ext
    · rfl
    · change G 0 = 0
      simpa only [G, hei0] using hg0
  · intro z hz
    rw [hq]
    exact ⟨(hside z hz.1).1, by simp only [G, e.left_inv hz.1]⟩

#print axioms exists_round_circle_transverse_level_coordinate
end MCWDClassification
