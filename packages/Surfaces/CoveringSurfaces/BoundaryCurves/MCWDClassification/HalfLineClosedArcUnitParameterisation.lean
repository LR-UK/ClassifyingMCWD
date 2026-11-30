module
public import MCWDClassification.HalfLineChartClosedArcPatches
public import MCWDClassification.EmbeddedSubarcUnitParameterisation
public import Mathlib.Topology.Instances.NNReal.Lemmas
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped NNReal
namespace MCWDClassification

/-- Literal real unit parameters for a genuine half-line endpoint patch.
Both its CLOSED carrier and its regular OPEN EDGE are retained exactly. -/
theorem halfline_chart_closed_arc_unit_parameterisation
    {K : Type*} [TopologicalSpace K]
    (e : OpenPartialHomeomorph K NNReal) (b : NNReal) (hb : 0 < b)
    (hI : Icc 0 b ⊆ e.target) :
    ∃ γ : ℝ → K,ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ 0 = e.symm 0 ∧ γ 1 = e.symm b ∧
      γ '' Icc 0 1 = e.symm '' Icc 0 b ∧
      γ '' Ioo 0 1 = e.symm '' Ioo 0 b := by
  let f : ℝ → K := fun t => e.symm (Real.toNNReal t)
  have hcoe (t : ℝ) (ht : 0 ≤ t) : (Real.toNNReal t : ℝ) = t := by
    have h : Real.toNNReal ((⟨t,ht⟩ : NNReal) : ℝ) = (⟨t,ht⟩ : NNReal) := Real.toNNReal_coe
    exact congrArg Subtype.val h
  have hmaps : MapsTo Real.toNNReal (Icc (0 : ℝ) b) (Icc (0 : NNReal) b) := by
    intro t ht
    refine ⟨(show (0 : NNReal) ≤ Real.toNNReal t from zero_le),?_⟩
    change (Real.toNNReal t : ℝ) ≤ (b : ℝ)
    rw [hcoe t ht.1]
    exact ht.2
  have hc : ContinuousOn f (Icc (0 : ℝ) b) :=
    e.symm.continuousOn.comp continuous_real_toNNReal.continuousOn (fun t ht => hI (hmaps ht))
  have hi : InjOn f (Icc (0 : ℝ) b) := by
    intro t ht s hs he
    have h := e.symm.injOn (hI (hmaps ht)) (hI (hmaps hs)) he
    have hreal := congrArg Subtype.val h
    change (Real.toNNReal t : ℝ) = (Real.toNNReal s : ℝ) at hreal
    rw [hcoe t ht.1,hcoe s hs.1] at hreal
    exact hreal
  have hcc : f '' Icc (0 : ℝ) b = e.symm '' Icc (0 : NNReal) b := by
    apply Subset.antisymm
    · rintro x ⟨t,ht,rfl⟩
      exact ⟨Real.toNNReal t,hmaps ht,rfl⟩
    · rintro x ⟨t,ht,rfl⟩
      refine ⟨(t : ℝ),⟨t.property,ht.2⟩,?_⟩
      dsimp only [f]
      rw [Real.toNNReal_coe]
  have hoo : f '' Ioo (0 : ℝ) b = e.symm '' Ioo (0 : NNReal) b := by
    apply Subset.antisymm
    · rintro x ⟨t,ht,rfl⟩
      refine ⟨Real.toNNReal t,?_,rfl⟩
      constructor
      · change (0 : ℝ) < (Real.toNNReal t : ℝ)
        rw [hcoe t ht.1.le]
        exact ht.1
      · change (Real.toNNReal t : ℝ) < (b : ℝ)
        rw [hcoe t ht.1.le]
        exact ht.2
    · rintro x ⟨t,ht,rfl⟩
      refine ⟨(t : ℝ),⟨ht.1,ht.2⟩,?_⟩
      dsimp only [f]
      rw [Real.toNNReal_coe]
  have hbR : (0 : ℝ) < (b : ℝ) := hb
  obtain ⟨hδc,hδi,hδ0,hδ1,hδcc,hδoo⟩ := embedded_interval_unit_parameterisation f 0 b hbR hc hi
  refine ⟨(fun t => f (0+((b : ℝ)-0)*t)),hδc,hδi,?_,?_,hδcc.trans hcc,hδoo.trans hoo⟩
  · rw [hδ0]
    simp only [f,Real.toNNReal_zero]
  · rw [hδ1]
    simp only [f,Real.toNNReal_coe]
end MCWDClassification
