module
public import MCWDClassification.FiniteAnalyticBoundarySideCounts
public import MCWDClassification.MeromorphicCompactUniformValence
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual compact analytic cuts have only finitely many exceptional
critical boundary values. Off them ALL boundary preimages have constructed,
disjoint analytic inverse branches over a common target neighbourhood, and
their complete local weighted count is the sum of their separate side
indicators. No target-overlay graph or final length partition is assumed. -/
theorem exists_finite_boundary_sheet_side_coordinates
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A) :
    ∃ E : Set ℂ,E.Finite ∧ ∀ y₀ ∉ E,
      let B := frontier C ∩ f.representative ⁻¹' {y₀}
      ∃ hB : B.Finite,
      letI := hB.fintype
      ∃ (O : Set ℂ) (q t : B → OpenPartialHomeomorph ℂ ℂ),
        IsOpen O ∧ y₀ ∈ O ∧ Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
        (∀ p : B,p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f.representative ∧
          AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target ∧
          (t p).source = (q p).target ∧ t p y₀ = 0 ∧ O ⊆ (q p).target ∧
          ∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative (C ∩ (q p).source) y =
            if (t p y).re < 0 then 1 else 0) ∧
        ∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative (C ∩ ⋃ p,(q p).source) y =
          ∑ p : B,(if (t p y).re < 0 then (1 : ℕ∞) else 0) := by
  have hf := f.analyticOnNhd_regularSet.mono hreg
  have hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f.representative w = f.representative z :=
    fun z _ => f.not_eventually_const hn z
  have hcrit := FunctionTheory.finite_critical_points_of_locally_nonconstant hK hf hnc
  let E := f.representative '' {p ∈ closure C | deriv f.representative p = 0}
  refine ⟨E,hcrit.image f.representative,?_⟩
  intro y₀ hy
  let B := frontier C ∩ f.representative ⁻¹' {y₀}
  obtain ⟨N,hN⟩ := f.exists_uniform_valence_compact_regular hn hK hreg
  have hB : B.Finite := (hN y₀).1.subset
    (fun p hp => ⟨frontier_subset_closure hp.1,hp.2⟩)
  refine ⟨hB,?_⟩
  exact MCWDClassification.exists_finite_boundary_side_counts hC hCc J hJ hdis hfront hB
    inter_subset_left (fun p hp => hf p (frontier_subset_closure hp.1))
    (fun p hp hzero => hy ⟨p,⟨frontier_subset_closure hp.1,hzero⟩,hp.2⟩)
    y₀ (fun _ hp => hp.2)
end WanderingDynamics.PlaneMeromorphicMap
