module
public import MCWDClassification.IntegralOrientationChartFamily

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace MCWDClassification
universe u

/-- Compatible normalized local chart maps give a globally coherent
generator family on the original surface. Compatibility is supplied by the
actual holomorphic chart-change calculation, separately from this assembly. -/
theorem exists_integral_generator_family_of_compatible_charts
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (c : integralLocalHomology n (0 : E))
    (hc : Bijective (fun k : ℤ => k • c))
    (hcompat : ∀ (p x : X) (hx : x ∈ (chartAt E p).source),
      (normalizedIntegralChartIso n (chartAt E p) x hx).hom.hom =
        (normalizedIntegralChartIso n (chartAt E x) x (mem_chart_source E x)).hom.hom) :
    ∃ μ : ∀ x : X, integralLocalHomology n x,
      LocallyRealizedIntegralClasses n μ univ ∧
      ∀ x, Bijective (fun k : ℤ => k • μ x) := by
  let μ : ∀ x : X, integralLocalHomology n x := fun x =>
    (normalizedIntegralChartIso n (chartAt E x) x (mem_chart_source E x)).inv.hom c
  have hcoord (p x : X) (hx : x ∈ (chartAt E p).source) :
      integralChartFamily n (chartAt E p) c x = μ x := by
    let I := normalizedIntegralChartIso n (chartAt E p) x hx
    let J := normalizedIntegralChartIso n (chartAt E x) x (mem_chart_source E x)
    have h : I.hom.hom = J.hom.hom := hcompat p x hx
    have hI : I.hom.hom (I.inv.hom c) = c :=
      congrArg (fun f => f.hom c) I.inv_hom_id
    have hJ : J.hom.hom (J.inv.hom c) = c :=
      congrArg (fun f => f.hom c) J.inv_hom_id
    apply J.toLinearEquiv.injective
    change J.hom.hom (integralChartFamily n (chartAt E p) c x) = J.hom.hom (J.inv.hom c)
    have heq : integralChartFamily n (chartAt E p) c x = I.inv.hom c := by
      simp only [integralChartFamily,dite_eq_left hx]
      rfl
    rw [heq,hJ,← h,hI]
  refine ⟨μ,?_,?_⟩
  · intro p _hp
    exact (integralChartFamily_locally_realized n (chartAt E p) c).local_global
      n _ μ (chartAt E p).source (fun x hx => hcoord p x hx) p (mem_chart_source E p)
  · intro x
    rw [← hcoord x x (mem_chart_source E x)]
    exact integralChartFamily_is_generator n (chartAt E x) c hc x (mem_chart_source E x)

end MCWDClassification
#print axioms MCWDClassification.exists_integral_generator_family_of_compatible_charts
