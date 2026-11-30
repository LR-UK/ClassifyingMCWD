module
public import MCWDClassification.RegularHarmonicPotential
public import MCWDClassification.RegularLeafRealChart

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                   
                                                                         -/
theorem deriv_ne_zero_of_regular_level_recurrence
    (f : ℂ → ℂ) (u v : ℂ → ℝ) (z : ℂ)
    (hf : DifferentiableAt ℂ f z) (hv : DifferentiableAt ℝ v (f z))
    (hrec : u =ᶠ[𝓝 z] v ∘ f) (hu : fderiv ℝ u z ≠ 0) :
    deriv f z ≠ 0 := by
  intro hz
  have hder := hf.hasDerivAt
  rw [hz] at hder
  have hzero : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z := by
    simpa using hder.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (v ∘ f) (0 : ℂ →L[ℝ] ℝ) z := by
    simpa using hv.hasFDerivAt.comp z hzero
  exact hu ((hcomp.congr_of_eventuallyEq hrec).fderiv)

/--Source: source/MCWD.pdf.                     
                                                                         -/
theorem target_regular_of_level_recurrence
    (f : ℂ → ℂ) (u v : ℂ → ℝ) (z : ℂ)
    (hf : DifferentiableAt ℂ f z) (hv : DifferentiableAt ℝ v (f z))
    (hrec : u =ᶠ[𝓝 z] v ∘ f) (hu : fderiv ℝ u z ≠ 0) :
    fderiv ℝ v (f z) ≠ 0 := by
  intro hz
  apply hu
  rw [hrec.fderiv_eq, fderiv_comp z hv (hf.restrictScalars ℝ), hz]
  simp

/-- The inverse-function theorem supplies an ambient local homeomorphism
at the regular source point. Restriction to the connected leaf remains a
separate step; no global leaf-image assertion is made here. -/
theorem exists_local_homeomorph_of_regular_level_recurrence
    (f : ℂ → ℂ) (u v : ℂ → ℝ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hv : DifferentiableAt ℝ v (f z))
    (hrec : u =ᶠ[𝓝 z] v ∘ f) (hu : fderiv ℝ u z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ (e : ℂ → ℂ) = f := by
  have hd := deriv_ne_zero_of_regular_level_recurrence f u v z hf.differentiableAt hv hrec hu
  have hs := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source, rfl⟩

end MCWDClassification
