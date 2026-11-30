module
public import MCWDClassification.NoncriticalAnalyticBoundaryImages
public import MCWDClassification.MeromorphicFullLocalBoundaryCounts

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap

/-- On an actual compact cut with finitely many nonanalytic boundary points,
the finite critical and corner-value exceptions are derived. At every other
value, the SAME full-count inverse branches admit a derived finite local
analytic overlay: each pair agrees exactly or meets only at the central
value. No common-edge or intersection alternative is an input. -/
theorem exists_full_local_counts_with_analytic_boundary_overlay
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J, TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J, ∀ D ∈ J, A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J, A)
    (T : Set ℂ) (hT : T.Finite)
    (hTreg : ∀ p ∈ frontier C, p ∉ T →
      FunctionTheory.HasRegularAnalyticArcAt (frontier C) p) :
    ∃ E : Set ℂ, E.Finite ∧ f.representative '' T ⊆ E ∧ ∀ y₀ ∉ E,
      let B := frontier C ∩ f.representative ⁻¹' {y₀}
      ∃ hB : B.Finite,
      letI := hB.fintype
      ∃ (O : Set ℂ) (q t : B → OpenPartialHomeomorph ℂ ℂ),
        IsOpen O ∧ y₀ ∈ O ∧ Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
        (∀ p : B, p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f.representative ∧
          AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target ∧
          (t p).source = (q p).target ∧ t p y₀ = 0 ∧ O ⊆ (q p).target ∧
          ∀ y ∈ O, MCWDClassification.fibreMultiplicity f.representative (C ∩ (q p).source) y =
            if (t p y).re < 0 then 1 else 0) ∧
        (∀ y ∈ O, MCWDClassification.fibreMultiplicity f.representative C y =
          MCWDClassification.fibreMultiplicity f.representative C y₀ +
            ∑ p : B, (if (t p y).re < 0 then (1 : ℕ∞) else 0)) ∧
        (∀ p : B, FunctionTheory.HasRegularAnalyticArcAt
          (f.representative '' (frontier C ∩ (q p).source)) y₀) ∧
        ∀ p r : B,
          (∀ z ∈ O, z ∈ f.representative '' (frontier C ∩ (q p).source) ↔
            z ∈ f.representative '' (frontier C ∩ (q r).source)) ∨
          (∀ z ∈ O, z ∈ (f.representative '' (frontier C ∩ (q p).source)) ∩
            (f.representative '' (frontier C ∩ (q r).source)) → z = y₀) := by
  classical
  obtain ⟨E₀, hE₀, hfamilies⟩ := f.exists_full_local_boundary_sheet_side_counts
    hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨E₀ ∪ f.representative '' T, hE₀.union (hT.image f.representative),
    subset_union_right, ?_⟩
  intro y₀ hy
  obtain ⟨hB, O, q, t, hOo, hyO, hpair, hbranches, hfull⟩ :=
    hfamilies y₀ (fun h => hy (Or.inl h))
  let := hB.fintype
  have hpreg : ∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y₀}),
      FunctionTheory.HasRegularAnalyticArcAt (frontier C) p.val := by
    intro p
    apply hTreg p.val p.property.1
    intro hpT
    exact hy (Or.inr ⟨p.val, hpT, p.property.2⟩)
  have himages : ∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y₀}),
      FunctionTheory.HasRegularAnalyticArcAt
        (f.representative '' (frontier C ∩ (q p).source)) y₀ := by
    intro p
    have hh := MCWDClassification.hasRegularAnalyticArcAt_image_conformal_chart
      (q p) (hbranches p).1 (hbranches p).2.2.1 (hbranches p).2.2.2.1 (hpreg p)
    have hpval : f.representative p.val = y₀ := p.property.2
    simpa only [(hbranches p).2.1, hpval] using hh
  obtain ⟨V, hVo, hyV, hV⟩ :=
    MCWDClassification.finite_regular_analytic_germs_common_neighbourhood
      (fun p => f.representative '' (frontier C ∩ (q p).source)) y₀ himages
  refine ⟨hB, O ∩ V, q, t, hOo.inter hVo, ⟨hyO, hyV⟩, hpair, ?_, ?_, himages, ?_⟩
  · intro p
    have hp := hbranches p
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      fun y hy => hp.2.2.2.2.2.2.1 hy.1, fun y hy => hp.2.2.2.2.2.2.2 y hy.1⟩
  · exact fun y hy => hfull y hy.1
  · intro p r
    rcases hV p r with heq | hiso
    · exact Or.inl (fun z hz => heq z hz.2)
    · exact Or.inr (fun z hz => hiso z hz.2)

end WanderingDynamics.PlaneMeromorphicMap


