module
public import MCWDClassification.TransverseArcCircleIsolation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Straighten the two ACTUAL real functions Re and g at a transverse point.
The derivative is triangular; nonvanishing in the imaginary direction proves
its invertibility, and Mathlib's real inverse-function theorem constructs the
ambient chart. No local injectivity or chart conclusion is assumed. -/
theorem exists_transverse_two_function_chart
    (g : ℂ → ℝ) (p : ℂ) (g' : ℂ →L[ℝ] ℝ)
    (hg : HasStrictFDerivAt g g' p) (htrans : g' Complex.I ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧
      (e : ℂ → ℂ) = fun z => (⟨z.re,g z⟩ : ℂ) := by
  let D : ℂ →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (Complex.reCLM.prod g')
  have hker : D.toLinearMap.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change D z = 0 at hz
    change z = 0
    have hre : z.re = 0 := by
      simpa [D] using congrArg Complex.re hz
    have hgz : g' z = 0 := by
      simpa [D] using congrArg Complex.im hz
    have hzI : z = z.im • Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hzI,map_smul] at hgz
    have him : z.im = 0 := (mul_eq_zero.mp hgz).resolve_right htrans
    exact Complex.ext hre him
  have hsurj : Surjective D :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective D hker
    (LinearMap.range_eq_top.mpr hsurj)
  let F : ℂ → ℂ := fun z => ⟨z.re,g z⟩
  have hstrict : HasStrictFDerivAt F D p := by
    exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasStrictFDerivAt.comp p
      (Complex.reCLM.hasStrictFDerivAt.prodMk hg)
  have hstrictE : HasStrictFDerivAt F E.toContinuousLinearMap p := hstrict
  exact ⟨hstrictE.toOpenPartialHomeomorph F,hstrictE.mem_toOpenPartialHomeomorph_source,
    hstrictE.toOpenPartialHomeomorph_coe⟩

end MCWDClassification

