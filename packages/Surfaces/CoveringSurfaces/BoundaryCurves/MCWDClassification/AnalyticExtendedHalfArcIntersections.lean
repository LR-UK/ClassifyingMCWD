module
public import MCWDClassification.EmbeddedHalfArcAxisGerm
public import MCWDClassification.RegularAnalyticArcIntersections
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Two genuine compact embedded HALF-arcs with regular analytic full-curve
extensions either have the same actual half-germ or meet only at the centre.
The one-sided alternatives are derived in a SHARED retained curve chart;
topological corner parameters are not assumed analytic. -/
theorem analytic_extended_half_arcs_coincide_or_intersection_isolated
    {A B : Set ℂ} (γ δ : ℝ → ℂ) (p : ℂ)
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1)) (hγ0 : γ 0 = p)
    (hδc : ContinuousOn δ (Icc 0 1)) (hδi : InjOn δ (Icc 0 1)) (hδ0 : δ 0 = p)
    (hA : FunctionTheory.HasRegularAnalyticArcAt A p)
    (hB : FunctionTheory.HasRegularAnalyticArcAt B p)
    (hγA : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → z ∈ A)
    (hδB : ∀ᶠ z in 𝓝 p,z ∈ δ '' Icc 0 1 → z ∈ B) :
    (∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 ↔ z ∈ δ '' Icc 0 1) ∨
      (∀ᶠ z in 𝓝 p,z ∈ (γ '' Icc 0 1) ∩ (δ '' Icc 0 1) → z = p) := by
  rcases regular_analytic_arcs_coincide_or_intersection_isolated hA hB with heq | hiso
  · obtain ⟨e,hpe,_,_,he0,haxis⟩ := hA
    have hγaxis : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → (e z).re = 0 := by
      filter_upwards [hγA,e.open_source.mem_nhds hpe] with z hz hze hzγ
      exact (haxis z hze).mp (hz hzγ)
    have hδaxis : ∀ᶠ z in 𝓝 p,z ∈ δ '' Icc 0 1 → (e z).re = 0 := by
      filter_upwards [hδB,heq,e.open_source.mem_nhds hpe] with z hz heqz hze hzδ
      exact (haxis z hze).mp (heqz.mpr (hz hzδ))
    obtain ⟨N,σ,hN,hpN,hNe,hσ,hγ⟩ :=
      embedded_half_arc_has_oriented_axis_germ γ p hγc hγi hγ0 e hpe he0 hγaxis
    obtain ⟨M,τ,hM,hpM,hMe,hτ,hδ⟩ :=
      embedded_half_arc_has_oriented_axis_germ δ p hδc hδi hδ0 e hpe he0 hδaxis
    by_cases hστ : σ = τ
    · left
      filter_upwards [hN.mem_nhds hpN,hM.mem_nhds hpM] with z hzN hzM
      rw [hγ z hzN,hδ z hzM,hστ]
    · right
      filter_upwards [hN.mem_nhds hpN,hM.mem_nhds hpM] with z hzN hzM hzBoth
      have hγz := (hγ z hzN).mp hzBoth.1
      have hδz := (hδ z hzM).mp hzBoth.2
      have him : (e z).im = 0 := by
        rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
        · exact False.elim (hστ rfl)
        · simp only [one_mul,neg_one_mul] at hγz hδz
          linarith [hγz.2,hδz.2]
        · simp only [one_mul,neg_one_mul] at hγz hδz
          linarith [hγz.2,hδz.2]
        · exact False.elim (hστ rfl)
      apply e.injOn (hNe hzN) hpe
      rw [he0]
      exact Complex.ext (hγz.1.trans (by rfl)) (him.trans (by rfl))
  · right
    filter_upwards [hiso,hγA,hδB] with z hz hza hzb hzBoth
    exact hz ⟨hza hzBoth.1,hzb hzBoth.2⟩
end MCWDClassification
