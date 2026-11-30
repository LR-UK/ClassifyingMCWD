module
public import MCWDClassification.MeromorphicFullLocalBoundaryCounts
public import MCWDClassification.CoordinateSignedBranchMass
public import MCWDClassification.NamedAlignedBranchSideMass
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual compact analytic source data derive full named boundary
branches, finite valence, and signed coordinate sheet counts on ANY
retained common analytic axis germ. No side-count or canonical charge
premise occurs. Negative/positive coordinate signs remain literal labels
for the later inverseAxisBank family. -/
theorem exists_actual_coordinate_signed_side_mass
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A) :
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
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
    ∃ (V : Set ℂ) (σ : B → Bool),IsOpen V ∧ y₀ ∈ V ∧ V ⊆ O ∩ e.source ∧
      (∀ l ∈ V,(e l).re < 0 →
        MCWDClassification.fibreMultiplicity f.representative C l = MCWDClassification.fibreMultiplicity f.representative C y₀ + ((Finset.univ.filter (fun i => σ i = true)).card : ℕ∞)) ∧
      (∀ r ∈ V,0 < (e r).re →
        MCWDClassification.fibreMultiplicity f.representative C r = MCWDClassification.fibreMultiplicity f.representative C y₀ + ((Finset.univ.filter (fun i => σ i = false)).card : ℕ∞)) ∧
      (∀ y ∈ V,(e y).re = 0 → MCWDClassification.fibreMultiplicity f.representative C y = MCWDClassification.fibreMultiplicity f.representative C y₀) ∧
      ∀ l ∈ V,(e l).re < 0 → ∀ r ∈ V,0 < (e r).re → ∀ w : ℝ≥0∞,
        (∑ j ∈ Finset.range N,
          ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then w else 0) +
           (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then w else 0))) =
          (Fintype.card B : ℝ≥0∞)*w := by
  classical
  obtain ⟨N,hNall⟩ := f.exists_uniform_weighted_valence_compact_regular hn hK hreg
  have hN (y : ℂ) : MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞) :=
    hNall C subset_closure y
  obtain ⟨E,hE,hfamilies⟩ := f.exists_full_local_boundary_sheet_side_counts
    hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨N,hN,E,hE,?_⟩
  intro y₀ hy
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull⟩ := hfamilies y₀ hy
  let := hB.fintype
  refine ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,?_⟩
  intro S e hpe he0 hS hgerm
  exact MCWDClassification.exists_coordinate_signed_branch_mass hC q t y₀
    (fun p => (hbranches p).2.1) (fun p => (hbranches p).2.2.1)
    (fun p => (hbranches p).2.2.2.2.1) O hO hyO (fun p => (hbranches p).2.2.2.2.2.2.1)
    (fun p => (hbranches p).2.2.2.2.2.2.2) (fun p => (hbranches p).2.2.2.2.2.1)
    e hpe he0 hS hgerm (MCWDClassification.fibreMultiplicity f.representative C) N hN hfull
end WanderingDynamics.PlaneMeromorphicMap
