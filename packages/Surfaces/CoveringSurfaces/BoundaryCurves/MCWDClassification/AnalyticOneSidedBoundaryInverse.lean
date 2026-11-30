module
public import MCWDClassification.OccupiedTargetInwardInverse
public import FunctionTheory.Conformal.CompactConformalInverse
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Noncritical analyticity CONSTRUCTS the actual original-function inverse
branch; occupied target geometry then DERIVES its one-sided placement in
the SAME marked source piece. No inverse/side/mean certificate premise. -/
theorem exists_analytic_one_sided_boundary_inverse
    {f : ℂ → ℂ} {C A V W : Set ℂ} {x p : ℂ}
    (hC : IsOpen C) (hpC : p ∈ C)
    (hpcl : p ∈ closure (connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x))
    (hmap : MapsTo f (connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x) V)
    (hVA : Disjoint V A) (hf : AnalyticAt ℂ f p) (hd : deriv f p ≠ 0)
    (e : ℂ ≃ₜ ℂ) (he0 : e (f p) = 0) (hW : IsOpen W) (hpW : f p ∈ W)
    (hside : ∀ w ∈ W,w ∈ V ↔ 0 < (e w).im) :
    ∃ (q : OpenPartialHomeomorph ℂ ℂ) (O : Set ℂ),p ∈ q.source ∧
      (q : ℂ → ℂ) = f ∧ AnalyticOnNhd ℂ q q.source ∧ AnalyticOnNhd ℂ q.symm q.target ∧
      IsOpen O ∧ f p ∈ O ∧ O ⊆ q.target ∧
      ∀ w ∈ O ∩ V,q.symm w ∈ connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x ∧
        f (q.symm w) = w := by
  have hfa : AnalyticOnNhd ℂ f ({p} : Set ℂ) := by
    intro v hv
    simpa only [mem_singleton_iff.mp hv] using hf
  have hfi : InjOn f ({p} : Set ℂ) := by
    intro v hv w hw _
    exact (mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hw).symm
  have hfd : ∀ v ∈ ({p} : Set ℂ),deriv f v ≠ 0 := by
    intro v hv
    simpa only [mem_singleton_iff.mp hv] using hd
  obtain ⟨q,hpq,hq,hqa,hqi⟩ := FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
    isCompact_singleton hfa hfi hfd
  obtain ⟨O,hO,hpO,hOT,hinside⟩ := exists_inward_inverse_neighbourhood_of_occupied_target_chart
    hC hpC hpcl hmap hVA q (hpq (mem_singleton p)) hq e he0 hW hpW hside
  exact ⟨q,O,hpq (mem_singleton p),hq,hqa,hqi,hO,hpO,hOT,hinside⟩
end MCWDClassification
