module
public import MCWDClassification.MappedBoundaryTwoSectorAlignment
public import MCWDClassification.MeromorphicFullLocalBoundaryCounts
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The constructed actual FULL boundary-side count admits genuine common
two-sector alignment whenever its mapped frontier branches share an actual
regular target-edge germ. The shared-EDGE germ is the explicit geometric
input; orientation labels and occupied sectors are DERIVED outputs. This
does not assert existence of the global finite target-edge overlay. -/
theorem exists_full_local_sheet_counts_with_common_edge_alignment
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
        (∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative C y =
          MCWDClassification.fibreMultiplicity f.representative C y₀ +
            ∑ p : B,(if (t p y).re < 0 then (1 : ℕ∞) else 0)) ∧
        ∀ (S : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ),
          y₀ ∈ e.source → e y₀ = 0 →
          (∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0) →
          (∀ p : B,∀ᶠ w in 𝓝 y₀,
            w ∈ f.representative '' (frontier C ∩ (q p).source) ↔ w ∈ S) →
          ∃ (σ : B → Bool) (P : MCWDClassification.TwoSidedCurvePlaque S y₀),
            P.neighborhood ⊆ O ∩ e.source ∧ (∀ p,P.neighborhood ⊆ (q p).target) ∧
            IsConnected P.lower ∧ IsConnected P.upper ∧
            ∀ p,∀ w ∈ P.neighborhood,(t p w).re < 0 ↔
              if σ p then w ∈ P.lower else w ∈ P.upper := by
  classical
  obtain ⟨E,hE,hfamilies⟩ := f.exists_full_local_boundary_sheet_side_counts hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨E,hE,?_⟩
  intro y₀ hy
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull⟩ := hfamilies y₀ hy
  let := hB.fintype
  refine ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,?_⟩
  intro S e hpe he0 hS hgerm
  exact MCWDClassification.exists_mapped_boundary_two_sector_alignment hC q t y₀
    (fun p => (hbranches p).2.1) (fun p => (hbranches p).2.2.1)
    (fun p => (hbranches p).2.2.2.2.1) O hO hyO (fun p => (hbranches p).2.2.2.2.2.2.1)
    (fun p => (hbranches p).2.2.2.2.2.2.2) (fun p => (hbranches p).2.2.2.2.2.1)
    e hpe he0 hS hgerm O hO hyO
end WanderingDynamics.PlaneMeromorphicMap

