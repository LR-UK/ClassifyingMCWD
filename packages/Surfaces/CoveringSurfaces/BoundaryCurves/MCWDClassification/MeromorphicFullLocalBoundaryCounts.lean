module
public import MCWDClassification.MeromorphicFiniteBoundarySheetSides
public import MCWDClassification.FullSourceBoundaryBranchCounts
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The SAME constructed finite critical exception and named analytic boundary
branches give the FULL local source sheet count: central interior weighted
valence plus the sum of actual occupied-side indicators. No constant interior
part, exhaustive branch covering, or final length partition is assumed. -/
theorem exists_full_local_boundary_sheet_side_counts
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
        ∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative C y =
          MCWDClassification.fibreMultiplicity f.representative C y₀ +
            ∑ p : B,(if (t p y).re < 0 then (1 : ℕ∞) else 0) := by
  classical
  obtain ⟨E,hE,hfamilies⟩ := f.exists_finite_boundary_sheet_side_coordinates hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨E,hE,?_⟩
  intro y₀ hy
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,_⟩ := hfamilies y₀ hy
  let := hB.fintype
  have hfull := MCWDClassification.fibreMultiplicity_eventually_eq_interior_add_boundary_branches
    hC hK (f.analyticOnNhd_regularSet.mono hreg) (fun z _ => f.not_eventually_const hn z) q
    (fun p => (hbranches p).2.1) hpair y₀
    (fun p => (hbranches p).2.2.2.2.2.2.1 hyO) (by
      intro p
      have hh := (q p).left_inv (hbranches p).1
      rw [(hbranches p).2.1,p.property.2] at hh
      rw [hh]
      exact p.property.1) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,(hbranches ⟨z,hz⟩).1⟩)
  obtain ⟨V,hVsub,hVo,hyV⟩ := mem_nhds_iff.mp hfull
  refine ⟨hB,O ∩ V,q,t,hO.inter hVo,⟨hyO,hyV⟩,hpair,?_,?_⟩
  · intro p
    have hp := hbranches p
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,
      fun y hy => hp.2.2.2.2.2.2.1 hy.1,fun y hy => hp.2.2.2.2.2.2.2 y hy.1⟩
  · intro y hy
    calc
      MCWDClassification.fibreMultiplicity f.representative C y =
          MCWDClassification.fibreMultiplicity f.representative C y₀ +
            ∑ p,MCWDClassification.fibreMultiplicity f.representative (C ∩ (q p).source) y := hVsub hy.2
      _ = _ := congrArg (MCWDClassification.fibreMultiplicity f.representative C y₀ + ·)
        (Finset.sum_congr rfl (fun p _ => (hbranches p).2.2.2.2.2.2.2 y hy.1))
end WanderingDynamics.PlaneMeromorphicMap
