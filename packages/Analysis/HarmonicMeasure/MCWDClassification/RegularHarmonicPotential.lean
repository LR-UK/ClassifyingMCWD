module
public import MCWDClassification.RegularPotentialConnectedFibres
public import Mathlib.Analysis.Complex.Harmonic.Analytic

@[expose] public section
open Set Function Filter Metric InnerProductSpace
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A regular harmonic point has an imaginary holomorphic potential with
nonzero derivative, on a disc contained in the prescribed neighbourhood. -/
theorem exists_regular_harmonic_imaginary_potential
    (u : ℂ → ℝ) (z e : ℂ) (hu : HarmonicAt u z)
    (he : fderiv ℝ u z e ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 z) :
    ∃ (r : ℝ) (q : ℂ → ℂ), 0 < r ∧ ball z r ⊆ U ∧
      AnalyticOnNhd ℂ q (ball z r) ∧ deriv q z ≠ 0 ∧
      ∀ w ∈ ball z r, u w = (q w).im := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hu.eventually.and hU)
  have hharm : HarmonicOnNhd u (ball z r) := fun w hw => (hb w hw).1
  obtain ⟨f, hf, hfu⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  let q : ℂ → ℂ := fun w => Complex.I * f w
  have hq : AnalyticOnNhd ℂ q (ball z r) := analyticOnNhd_const.mul hf
  have hread : ∀ w ∈ ball z r, u w = (q w).im := by
    intro w hw
    simpa [q, Complex.mul_im] using (hfu hw).symm
  have hdz : deriv q z ≠ 0 := by
    intro hz
    have hder := (hq z (mem_ball_self hr)).differentiableAt.hasDerivAt
    rw [hz] at hder
    have hzero : HasFDerivAt q (0 : ℂ →L[ℝ] ℂ) z := by
      simpa using hder.hasFDerivAt.restrictScalars ℝ
    have him : HasFDerivAt (fun w => (q w).im) (0 : ℂ →L[ℝ] ℝ) z := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp z hzero
    have heq : (fun w => (q w).im) =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
      exact (hread w hw).symm
    have hdu : fderiv ℝ u z = 0 := heq.fderiv_eq.symm.trans him.fderiv
    exact he (by rw [hdu]; rfl)
  exact ⟨r, q, hr, (fun w hw => (hb w hw).2), hq, hdz, hread⟩

/-- At a regular harmonic point, equality of connected leaves supplies the
local level relation needed in the paper's affine-factor argument. -/
theorem exists_local_levels_of_regular_harmonic
    (u v : ℂ → ℝ) (z e : ℂ) (hu : HarmonicAt u z)
    (he : fderiv ℝ u z e ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 z)
    (hleaves : ∀ x, levelComponent u x = levelComponent v x) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y := by
  obtain ⟨r, q, hr, hbU, hq, hd, hread⟩ :=
    exists_regular_harmonic_imaginary_potential u z e hu he U hU
  obtain ⟨V, hVo, hzV, hVb, hl⟩ := exists_local_levels_of_regular_potential
    q u v z (hq z (mem_ball_self hr)) hd (ball z r) isOpen_ball (mem_ball_self hr)
    hread hleaves
  exact ⟨V, hVo, hzV, hVb.trans hbU, hl⟩
end MCWDClassification


