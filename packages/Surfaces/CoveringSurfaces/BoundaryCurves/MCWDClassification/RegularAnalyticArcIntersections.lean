module
public import MCWDClassification.AnalyticArcCountableCharts
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Restricting a second genuine analytic curve to its real axis parameter,
Mathlib's real-analytic isolated-zero principle gives either germ inclusion
or an isolated intersection. No intersection alternative is assumed. -/
theorem analytic_arc_charts_inclusion_or_isolated_intersection
    {S T : Set ℂ} {p : ℂ}
    (a b : OpenPartialHomeomorph ℂ ℂ)
    (hpa : p ∈ a.source) (hpb : p ∈ b.source)
    (ha : AnalyticOnNhd ℂ a a.source)
    (hbi : AnalyticOnNhd ℂ b.symm b.target)
    (_ha0 : a p = 0) (hb0 : b p = 0)
    (hSa : ∀ z ∈ a.source, z ∈ S ↔ (a z).re = 0)
    (hTb : ∀ z ∈ b.source, z ∈ T ↔ (b z).re = 0) :
    (∀ᶠ z in 𝓝 p, z ∈ T → z ∈ S) ∨
      (∀ᶠ z in 𝓝 p, z ∈ S ∩ T → z = p) := by
  let α : ℝ → ℂ := fun t => b.symm ((t : ℂ) * Complex.I)
  let H : ℝ → ℝ := fun t => (a (α t)).re
  have hbtarget : (0 : ℂ) ∈ b.target := hb0 ▸ b.map_source hpb
  have hα0 : α 0 = p := by simpa [α, hb0] using b.left_inv hpb
  have hline : AnalyticAt ℝ (fun t : ℝ => (t : ℂ) * Complex.I) 0 :=
    (Complex.ofRealCLM.analyticAt 0).mul analyticAt_const
  have hα : AnalyticAt ℝ α 0 := by
    have hbline : AnalyticAt ℝ b.symm (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hbi 0 hbtarget).restrictScalars (𝕜 := ℝ)
    exact hbline.comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hline
  have hH : AnalyticAt ℝ H 0 := by
    have haa : AnalyticAt ℝ a (α 0) := by simpa only [hα0] using (ha p hpa).restrictScalars (𝕜 := ℝ)
    exact (Complex.reCLM.analyticAt _).comp (haa.comp hα)
  let θ : ℂ → ℝ := fun z => (b z).im
  have hθ0 : θ p = 0 := by simp [θ, hb0]
  have hθ : Tendsto θ (𝓝 p) (𝓝 0) := by
    rw [← hθ0]
    exact Complex.continuous_im.continuousAt.comp
      (b.continuousOn.continuousAt (b.open_source.mem_nhds hpb))
  have hback : ∀ z ∈ b.source, z ∈ T → α (θ z) = z := by
    intro z hz hzT
    have heq : b z = (θ z : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [θ, (hTb z hz).mp hzT]
    simpa [α, ← heq] using b.left_inv hz
  rcases hH.eventually_eq_zero_or_eventually_ne_zero with heq | hne
  · left
    filter_upwards [hθ.eventually heq, a.open_source.mem_nhds hpa,
      b.open_source.mem_nhds hpb] with z hz hza hzb hzT
    apply (hSa z hza).mpr
    simpa [H, hback z hzb hzT] using hz
  · right
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hθ.eventually hne, a.open_source.mem_nhds hpa,
      b.open_source.mem_nhds hpb] with z hz hza hzb hzST
    by_contra hzp
    have hθne : θ z ≠ 0 := by
      intro hzero
      have heq : b z = b p := by
        apply Complex.ext
        · simp [hb0, (hTb z hzb).mp hzST.2]
        · simpa [θ, hb0] using hzero
      exact hzp (b.injOn hzb hpb heq)
    apply hz hθne
    dsimp [H]
    rw [hback z hzb hzST.2]
    exact (hSa z hza).mp hzST.1

/-- A regular analytic arc is not locally a singleton: its retained
imaginary-axis parameter supplies distinct arbitrarily close points. -/
theorem regular_analytic_arc_not_locally_singleton
    {S : Set ℂ} {p : ℂ}
    (hS : FunctionTheory.HasRegularAnalyticArcAt S p) :
    ¬ (∀ᶠ z in 𝓝 p, z ∈ S → z = p) := by
  obtain ⟨b, hpb, _, hbi, hb0, hSb⟩ := hS
  let α : ℝ → ℂ := fun t => b.symm ((t : ℂ) * Complex.I)
  have hbtarget : (0 : ℂ) ∈ b.target := hb0 ▸ b.map_source hpb
  have hα0 : α 0 = p := by simpa [α, hb0] using b.left_inv hpb
  have hline : ContinuousAt (fun t : ℝ => (t : ℂ) * Complex.I) 0 := by fun_prop
  have hα : Tendsto α (𝓝 0) (𝓝 p) := by
    rw [← hα0]
    have hbc : ContinuousAt b.symm (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using b.symm.continuousOn.continuousAt (b.open_target.mem_nhds hbtarget)
    exact hbc.comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hline
  have htarget : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) * Complex.I ∈ b.target :=
    hline.eventually (by simpa using b.open_target.mem_nhds hbtarget)
  intro hiso
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [hα.eventually hiso, htarget] with t ht htarg
    have hαS : α t ∈ S := by
      apply (hSb _ (b.map_target htarg)).mpr
      simp only [b.right_inv htarg]
      simp
    have hαp : α t = p := ht hαS
    have heq : (t : ℂ) * Complex.I = 0 := by
      rw [← b.right_inv htarg]
      simpa [α, hb0] using congrArg b hαp
    simpa using congrArg Complex.im heq
  have hfalse : ∀ᶠ t : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [hzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
    exact hne ht
  exact hfalse.exists.elim (fun _ h => h)

/-- Two genuine regular analytic arc germs either coincide as actual set
germs or have an isolated intersection. Both possible inclusions are
obtained from the real-analytic isolated-zero theorem; the regular arc
parameter rules out a singleton germ. -/
theorem regular_analytic_arcs_coincide_or_intersection_isolated
    {S T : Set ℂ} {p : ℂ}
    (hS : FunctionTheory.HasRegularAnalyticArcAt S p)
    (hT : FunctionTheory.HasRegularAnalyticArcAt T p) :
    (∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ T) ∨
      (∀ᶠ z in 𝓝 p, z ∈ S ∩ T → z = p) := by
  obtain ⟨a, hpa, ha, hai, ha0, hSa⟩ := hS
  obtain ⟨b, hpb, hb, hbi, hb0, hTb⟩ := hT
  rcases analytic_arc_charts_inclusion_or_isolated_intersection
    a b hpa hpb ha hbi ha0 hb0 hSa hTb with hTS | hiso
  · rcases analytic_arc_charts_inclusion_or_isolated_intersection
      b a hpb hpa hb hai hb0 ha0 hTb hSa with hST | hiso
    · left
      filter_upwards [hTS, hST] with z hzTS hzST
      exact ⟨hzST, hzTS⟩
    · exfalso
      apply regular_analytic_arc_not_locally_singleton
        (S := T) ⟨b, hpb, hb, hbi, hb0, hTb⟩
      filter_upwards [hTS, hiso] with z hzTS hziso hzT
      exact hziso ⟨hzT, hzTS hzT⟩
  · exact Or.inr hiso

end MCWDClassification


