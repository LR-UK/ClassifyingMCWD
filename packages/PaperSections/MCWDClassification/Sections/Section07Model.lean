module
public import MCWDClassification.BlaschkeModelDomainConnectedness

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.           
                                                                         
                                                                           
                                                                    -/
theorem proposition_7_1 :
    ∃ b : ℕ → FunctionTheory.FiniteBlaschkeProduct,
    ∃ U : ℕ → Set ℂ, ∃ r : ℕ → ℝ,
      (∀ n, (b n).degreePred + 1 = 2) ∧
      (∀ n, U n ⊆ Metric.ball (0 : ℂ) 1 ∧ IsOpen (U n) ∧
        IsConnected (U n) ∧ (0 : ℂ) ∈ U n) ∧
      (∀ n, (b n).eval 0 = 0) ∧
      (∀ n, ∃ g : U n → U (n + 1),
        (∀ z, (g z : ℂ) = (b n).eval z) ∧ IsCoveringMap g ∧
          ∀ y : U (n + 1), (g ⁻¹' {y}).ncard = 2) ∧
      StrictMono r ∧ (∀ n, r n ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ n, InjOn (b n).eval (Metric.ball (0 : ℂ) (r n)) := by
  obtain ⟨D⟩ := ModelInfiniteHoleData.nonempty
  let ha : ∀ n, |D.parameter n| < 1 := fun n => by
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  let b : ℕ → FunctionTheory.FiniteBlaschkeProduct :=
    fun n => modelBlaschke (D.parameter n) (ha n)
  refine ⟨b, D.domain, D.radius, ?_, ?_, ?_, ?_, D.radius_strict,
    D.radius_mem, D.radius_limit, ?_⟩
  · intro n
    simp [b]
  · intro n
    exact ⟨D.domain_subset_disc n, D.isOpen_domain n, D.isConnected_domain n,
      D.zero_mem_domain n⟩
  · intro n
    simp only [b, modelBlaschke_eval, modelBlaschkeEval_zero]
  · intro n
    refine ⟨D.domainMap n, ?_, D.isCoveringMap_domainMap n, D.domainMap_fibre_ncard n⟩
    intro z
    exact (modelBlaschke_eval (D.parameter n) (ha n) z).symm
  · intro n x hx y hy h
    apply D.injective n (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    simpa only [b, modelBlaschke_eval] using h

end MCWDClassification
