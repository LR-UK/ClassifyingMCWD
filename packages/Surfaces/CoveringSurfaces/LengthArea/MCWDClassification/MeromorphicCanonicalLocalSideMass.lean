module
public import MCWDClassification.MeromorphicCommonEdgeAlignment
public import MCWDClassification.NamedAlignedBranchSideMass
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual local side-mass assembly. The compact analytic source DERIVES one
finite global valence bound. On any actual shared regular target-edge germ,
the SAME named branches give constant sector counts and the TWO separately
counted missing-edge side masses sum to card(B) times any ENNReal weight.
No valence bound, side count, common-edge existence, global overlay or final
length partition is an added premise. -/
theorem exists_actual_local_canonical_side_mass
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
          ∃ (σ : B → Bool) (P : MCWDClassification.TwoSidedCurvePlaque S y₀),
            P.neighborhood ⊆ O ∩ e.source ∧ (∀ p,P.neighborhood ⊆ (q p).target) ∧
            IsConnected P.lower ∧ IsConnected P.upper ∧
            (∀ p,∀ w ∈ P.neighborhood,(t p w).re < 0 ↔
              if σ p then w ∈ P.lower else w ∈ P.upper) ∧
            (∀ l ∈ P.lower,MCWDClassification.fibreMultiplicity f.representative C l =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)) ∧
            (∀ r ∈ P.upper,MCWDClassification.fibreMultiplicity f.representative C r =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)) ∧
            (∀ x ∈ S ∩ P.neighborhood,MCWDClassification.fibreMultiplicity f.representative C x =
              MCWDClassification.fibreMultiplicity f.representative C y₀) ∧
            ∀ l ∈ P.lower,∀ r ∈ P.upper,∀ w : ℝ≥0∞,
              (∑ j ∈ Finset.range N,
                ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then w else 0) +
                 (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then w else 0))) =
                (Fintype.card B : ℝ≥0∞) * w := by
  classical
  obtain ⟨N,hNall⟩ := f.exists_uniform_weighted_valence_compact_regular hn hK hreg
  have hN (y : ℂ) : MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞) :=
    hNall C subset_closure y
  obtain ⟨E,hE,hfamilies⟩ := f.exists_full_local_sheet_counts_with_common_edge_alignment hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨N,hN,E,hE,?_⟩
  intro y₀ hy
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,haligned⟩ := hfamilies y₀ hy
  let := hB.fintype
  refine ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,?_⟩
  intro S e hpe he0 hS hgerm
  obtain ⟨σ,P,hPsub,hPtargets,hLconn,hRconn,hside⟩ := haligned S e hpe he0 hS hgerm
  have hcounts := MCWDClassification.full_counts_on_aligned_two_sectors P σ
    (MCWDClassification.fibreMultiplicity f.representative C)
    (MCWDClassification.fibreMultiplicity f.representative C y₀)
    (fun i y => (t i y).re < 0)
    (fun y hy => hfull y (hPsub hy).1) hside
  refine ⟨σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hcounts.1,hcounts.2.1,hcounts.2.2,?_⟩
  intro l hl r hr w
  exact MCWDClassification.canonical_two_side_mass_of_named_branches σ
    (MCWDClassification.fibreMultiplicity f.representative C y₀)
    (MCWDClassification.fibreMultiplicity f.representative C l)
    (MCWDClassification.fibreMultiplicity f.representative C r) N
    (hN y₀) (hN l) (hN r) (hcounts.1 l hl) (hcounts.2.1 r hr) w
end WanderingDynamics.PlaneMeromorphicMap
