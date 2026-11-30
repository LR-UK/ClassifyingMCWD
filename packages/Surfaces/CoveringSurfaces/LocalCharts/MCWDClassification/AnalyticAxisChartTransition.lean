module
public import MCWDClassification.AnalyticBoundaryParameterTransition
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- The inverse imaginary-axis parameter of an ACTUAL analytic conformal
chart is real analytic with nonzero real tangent. Both facts follow from
the holomorphic inverse and its injectivity; they are not extra arc data. -/
theorem analytic_inverse_axis_parameter_at
    (a : OpenPartialHomeomorph ℂ ℂ) (hai : AnalyticOnNhd ℂ a.symm a.target)
    {v : ℝ} (hv : (v : ℂ)*Complex.I ∈ a.target) :
    AnalyticAt ℝ (fun u : ℝ => a.symm ((u : ℂ)*Complex.I)) v ∧
      deriv (fun u : ℝ => a.symm ((u : ℂ)*Complex.I)) v ≠ 0 := by
  have hline : AnalyticAt ℝ (fun u : ℝ => (u : ℂ)*Complex.I) v :=
    (Complex.ofRealCLM.analyticAt _).mul analyticAt_const
  have ha : AnalyticAt ℝ a.symm ((v : ℂ)*Complex.I) := (hai _ hv).restrictScalars (𝕜 := ℝ)
  have had : deriv a.symm ((v : ℂ)*Complex.I) ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hai.differentiableOn a.open_target a.symm.injOn hv
  have hl : HasDerivAt (fun u : ℝ => (u : ℂ)*Complex.I) Complex.I v := by
    simpa using (hasDerivAt_id v).ofReal_comp.mul_const Complex.I
  have hc := (hai _ hv).differentiableAt.hasDerivAt.scomp v hl
  refine ⟨ha.comp (f := fun u : ℝ => (u : ℂ)*Complex.I) hline,?_⟩
  change deriv (a.symm ∘ (fun u : ℝ => (u : ℂ)*Complex.I)) v ≠ 0
  rw [hc.deriv]
  exact smul_ne_zero Complex.I_ne_zero had

/-- On an ACTUAL common physical regular arc, TWO conformal-axis charts
DERIVE their analytic, noncritical real transition and exact local inverse
factorization. No assumed transition, Jacobian, density relation or C1
regularity of a raw topological edge parameter is used. -/
theorem axis_chart_overlap_real_transition
    {S : Set ℂ} (a b : OpenPartialHomeomorph ℂ ℂ)
    (hai : AnalyticOnNhd ℂ a.symm a.target) (hb : AnalyticOnNhd ℂ b b.source)
    (hSa : ∀ z ∈ a.source,z ∈ S ↔ (a z).re = 0)
    (hSb : ∀ z ∈ b.source,z ∈ S ↔ (b z).re = 0)
    {v : ℝ} (hv : (v : ℂ)*Complex.I ∈ a.target)
    (hp : a.symm ((v : ℂ)*Complex.I) ∈ b.source) :
    let α : ℝ → ℂ := fun u => a.symm ((u : ℂ)*Complex.I)
    let β : ℝ → ℂ := fun u => b.symm ((u : ℂ)*Complex.I)
    let h : ℝ → ℝ := fun u => (b (α u)).im
    ∃ I : Set ℝ,IsOpen I ∧ v ∈ I ∧ AnalyticOnNhd ℝ h I ∧
      (∀ u ∈ I,deriv h u ≠ 0) ∧
      ∀ u ∈ I,α u ∈ b.source ∧ b (α u) = (h u : ℂ)*Complex.I ∧ α u = β (h u) := by
  let α : ℝ → ℂ := fun u => a.symm ((u : ℂ)*Complex.I)
  obtain ⟨hα,hαd⟩ := analytic_inverse_axis_parameter_at a hai hv
  have hlin : ContinuousAt (fun u : ℝ => (u : ℂ)*Complex.I) v := by fun_prop
  have hnearT : ∀ᶠ u : ℝ in 𝓝 v,(u : ℂ)*Complex.I ∈ a.target :=
    hlin.preimage_mem_nhds (a.open_target.mem_nhds hv)
  have hnearB : ∀ᶠ u : ℝ in 𝓝 v,α u ∈ b.source :=
    hα.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hp)
  have haxis : ∀ᶠ u : ℝ in 𝓝 v,(b (α u)).re = 0 := by
    filter_upwards [hnearT,hnearB] with u huT huB
    have hphy : α u ∈ S := by
      apply (hSa _ (a.map_target huT)).mpr
      rw [a.right_inv huT]
      simp
    exact (hSb _ huB).mp hphy
  simpa only [id_eq] using
    exists_nondegenerate_analytic_boundary_parameter_transition (F := id) hα hαd
      analyticAt_id (by simp) b hb hp haxis

end MCWDClassification
