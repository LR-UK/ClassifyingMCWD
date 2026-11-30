module
public import MCWDClassification.MeromorphicCanonicalLocalSideMass
public import MCWDClassification.PhysicalBoundaryBranchGerms
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Derived WHOLE physical-image regularity supplies the common edge for
EVERY actual retained source branch. Choose a genuine analytic chart of
that physical image, derive all branch germ equalities, and invoke the
checked canonical TWO-side mass without an independent common-edge input.
Names, occupied side labels, full counts and doubled missing-edge mass are
retained. The finite exceptions come from actual branch counts and the
already constructed physical image exceptions. -/
theorem exists_physical_image_local_canonical_side_mass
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
    (V : Set ℂ) (hV : IsOpen V) :
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ ∀ y₀ ∈ (f.representative '' frontier C) ∩ V, y₀ ∉ E →
      ∃ e : OpenPartialHomeomorph ℂ ℂ, y₀ ∈ e.source ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        e y₀ = 0 ∧ (∀ w ∈ e.source, w ∈ f.representative '' frontier C ↔ (e w).re = 0) ∧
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
        (∀ p : B, ∀ᶠ w in 𝓝 y₀,
          w ∈ f.representative '' (frontier C ∩ (q p).source) ↔
            w ∈ f.representative '' frontier C) ∧
          ∃ (σ : B → Bool) (P : MCWDClassification.TwoSidedCurvePlaque (f.representative '' frontier C) y₀),
            P.neighborhood ⊆ (O ∩ V) ∩ e.source ∧ (∀ p,P.neighborhood ⊆ (q p).target) ∧
            IsConnected P.lower ∧ IsConnected P.upper ∧
            (∀ p,∀ w ∈ P.neighborhood,(t p w).re < 0 ↔
              if σ p then w ∈ P.lower else w ∈ P.upper) ∧
            (∀ l ∈ P.lower,MCWDClassification.fibreMultiplicity f.representative C l =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)) ∧
            (∀ r ∈ P.upper,MCWDClassification.fibreMultiplicity f.representative C r =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)) ∧
            (∀ x ∈ (f.representative '' frontier C) ∩ P.neighborhood,MCWDClassification.fibreMultiplicity f.representative C x =
              MCWDClassification.fibreMultiplicity f.representative C y₀) ∧
            ∀ l ∈ P.lower,∀ r ∈ P.upper,∀ w : ℝ≥0∞,
              (∑ j ∈ Finset.range N,
                ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then w else 0) +
                 (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then w else 0))) =
                (Fintype.card B : ℝ≥0∞) * w := by
  classical
  obtain ⟨N,hN,E₁,hE₁,hfamilies⟩ :=
    f.exists_actual_local_canonical_side_mass hn C hC hCc hK hreg J hJ hdis hfront
  refine ⟨N,hN,E₁ ∪ E₀,hE₁.union hE₀,?_⟩
  intro y₀ hy hyE
  have hy₀ : y₀ ∉ E₀ := fun h => hyE (Or.inr h)
  have hphysical := himage y₀ hy.1 hy₀
  obtain ⟨e,hye,he,hei,he0,haxis⟩ := hphysical
  obtain ⟨hB,O,q,t,hO,hyO,hpair,hbranches,hfull,_⟩ :=
    hfamilies y₀ (fun h => hyE (Or.inl h))
  let := hB.fintype
  have hgerm : ∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y₀}), ∀ᶠ w in 𝓝 y₀,
      w ∈ f.representative '' (frontier C ∩ (q p).source) ↔
        w ∈ f.representative '' frontier C := by
    intro p
    have hpT : p.val ∉ T := by
      intro h
      exact hy₀ (hTE ⟨p.val,h,p.property.2⟩)
    exact MCWDClassification.actual_conformal_branch_germ_eq_regular_image
      (q p) (hbranches p).1 (hbranches p).2.1
      (hbranches p).2.2.1 (hbranches p).2.2.2.1 p.property.2
      (hsource p.val p.property.1 hpT) ⟨e,hye,he,hei,he0,haxis⟩
  obtain ⟨σ,P,hPsub,hPtargets,hLconn,hRconn,hside⟩ :=
    MCWDClassification.exists_mapped_boundary_two_sector_alignment hC q t y₀
      (fun p => (hbranches p).2.1) (fun p => (hbranches p).2.2.1)
      (fun p => (hbranches p).2.2.2.2.1) O hO hyO
      (fun p => (hbranches p).2.2.2.2.2.2.1)
      (fun p => (hbranches p).2.2.2.2.2.2.2)
      (fun p => (hbranches p).2.2.2.2.2.1)
      e hye he0 haxis hgerm (O ∩ V) (hO.inter hV) ⟨hyO,hy.2⟩
  have hcounts := MCWDClassification.full_counts_on_aligned_two_sectors P σ
    (MCWDClassification.fibreMultiplicity f.representative C)
    (MCWDClassification.fibreMultiplicity f.representative C y₀)
    (fun i y => (t i y).re < 0)
    (fun y hy => hfull y (hPsub hy).1.1) hside
  refine ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hcounts.1,hcounts.2.1,hcounts.2.2,?_⟩
  intro l hl r hr w
  exact MCWDClassification.canonical_two_side_mass_of_named_branches σ
    (MCWDClassification.fibreMultiplicity f.representative C y₀)
    (MCWDClassification.fibreMultiplicity f.representative C l)
    (MCWDClassification.fibreMultiplicity f.representative C r) N
    (hN y₀) (hN l) (hN r) (hcounts.1 l hl) (hcounts.2.1 r hr) w

end WanderingDynamics.PlaneMeromorphicMap


