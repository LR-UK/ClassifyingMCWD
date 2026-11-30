module
public import MCWDClassification.MeromorphicCoordinateSignedMass
public import MCWDClassification.PhysicalBoundaryBranchGerms
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Derived physical-overlay regularity supplies the SAME common germ
for every actual source branch. Coordinate-signed canonical charges may
then be evaluated in ANY retained physical-axis chart, preserving its
literal negative/positive labels. No common-germ or side-count conclusion
is supplied as a premise. -/
theorem exists_physical_coordinate_signed_side_mass
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A)
    (T E₀ : Set ℂ) (hE₀ : E₀.Finite) (hTE : f.representative '' T ⊆ E₀)
    (hsource : ∀ p ∈ frontier C,p ∉ T → FunctionTheory.HasRegularAnalyticArcAt (frontier C) p)
    (himage : ∀ y ∈ f.representative '' frontier C,y ∉ E₀ →
      FunctionTheory.HasRegularAnalyticArcAt (f.representative '' frontier C) y)
 :
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ ∀ y₀ ∈ f.representative '' frontier C,y₀ ∉ E →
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
        (∀ p : B,∀ᶠ w in 𝓝 y₀,
          w ∈ f.representative '' (frontier C ∩ (q p).source) ↔ w ∈ f.representative '' frontier C) ∧
        ∀ (e : OpenPartialHomeomorph ℂ ℂ),
          y₀ ∈ e.source → e y₀ = 0 →
          (∀ w ∈ e.source,w ∈ f.representative '' frontier C ↔ (e w).re = 0) →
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
  obtain ⟨N,hN,E₁,hE₁,hfamilies⟩ := f.exists_actual_coordinate_signed_side_mass
    hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨N,hN,E₁ ∪ E₀,hE₁.union hE₀,?_⟩
  intro y₀ hy hyE
  have hy₀ : y₀ ∉ E₀ := fun h => hyE (Or.inr h)
  have hphysical := himage y₀ hy hy₀
  obtain ⟨e,hye,he,hei,he0,haxis⟩ := hphysical
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hcoordinate⟩ :=
    hfamilies y₀ (fun h => hyE (Or.inl h))
  let := hB.fintype
  have hgerm : ∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y₀}),∀ᶠ w in 𝓝 y₀,
      w ∈ f.representative '' (frontier C ∩ (q p).source) ↔ w ∈ f.representative '' frontier C := by
    intro p
    have hpT : p.val ∉ T := by
      intro h
      exact hy₀ (hTE ⟨p.val,h,p.property.2⟩)
    exact MCWDClassification.actual_conformal_branch_germ_eq_regular_image
      (q p) (hbranches p).1 (hbranches p).2.1
      (hbranches p).2.2.1 (hbranches p).2.2.2.1 p.property.2
      (hsource p.val p.property.1 hpT) ⟨e,hye,he,hei,he0,haxis⟩
  refine ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,?_⟩
  intro c hpc hc0 hcaxis
  exact hcoordinate (f.representative '' frontier C) c hpc hc0 hcaxis hgerm
end WanderingDynamics.PlaneMeromorphicMap
