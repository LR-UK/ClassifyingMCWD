module
public import MCWDClassification.PhysicalCoordinateSignedMass
public import MCWDClassification.ActualSignedBankSheetConstancy
public import MCWDClassification.CoordinateLayerFrontierCharge
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual physical-source branches and an ORIGINAL placed signed-bank
rectangle derive its full two signed sheet counts and exact canonical
charge. Counts are constant on the WHOLE rectangle, not just a sample
bank, and the Boolean signs are the literal original inverseAxisBank signs.
The centered chart is the one derived from retained edge geometry. -/
theorem exists_physical_signed_bank_rectangle_mass
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A)
    (T E₀ : Set ℂ) (hE₀ : E₀.Finite) (hTE : f.representative '' T ⊆ E₀)
    (hsource : ∀ p ∈ frontier C,p ∉ T → FunctionTheory.HasRegularAnalyticArcAt (frontier C) p)
    (himage : ∀ y ∈ f.representative '' frontier C,y ∉ E₀ →
      FunctionTheory.HasRegularAnalyticArcAt (f.representative '' frontier C) y) :
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ ∀ p ∈ f.representative '' frontier C,p ∉ E →
      let B := frontier C ∩ f.representative ⁻¹' {p}
      ∃ hB : B.Finite,letI := hB.fintype
      ∀ (e c : OpenPartialHomeomorph ℂ ℂ) (d u v η : ℝ),
        p ∈ c.source → c p = 0 →
        (∀ w ∈ c.source,w ∈ f.representative '' frontier C ↔ (c w).re = 0) →
        (∀ w,(c w).re = (e w).re) →
        0 < η → u ≤ v → p = MCWDClassification.inverseAxisBank e d 0 u →
        (∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc u v,MCWDClassification.inverseAxisOffsetCoord d h t ∈ e.target) →
        (∀ h : ℝ,0 < |h| → |h| ≤ η → ∀ t ∈ Icc u v,
          MCWDClassification.inverseAxisBank e d h t ∉ f.representative '' frontier C) →
        ∃ (σ : B → Bool) (m : Bool → ℕ∞),
          (∀ s,m s ≤ (N : ℕ∞)) ∧
          (∀ (s : Bool) (h : ℝ),0 < h → h ≤ η → ∀ t ∈ Icc u v,
            MCWDClassification.fibreMultiplicity f.representative C
              (MCWDClassification.inverseAxisBank e d (if s then h else -h) t) = m s) ∧
          m false = MCWDClassification.fibreMultiplicity f.representative C p +
            ((Finset.univ.filter (fun b => σ b = true)).card : ℕ∞) ∧
          m true = MCWDClassification.fibreMultiplicity f.representative C p +
            ((Finset.univ.filter (fun b => σ b = false)).card : ℕ∞) ∧
          (∀ Ω : Set ℂ,IsOpen Ω → p ∈ Ω → ∀ level : ℕ∞,
            p ∈ frontier (Ω ∩ {y | level ≤ MCWDClassification.fibreMultiplicity f.representative C y}) →
              ¬ level ≤ MCWDClassification.fibreMultiplicity f.representative C p) ∧
          ∀ w : ℝ≥0∞,(∑ k ∈ Finset.range N,
            ((if ¬ (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C p ∧
                  (k+1 : ℕ∞) ≤ m false then w else 0) +
             (if ¬ (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C p ∧
                  (k+1 : ℕ∞) ≤ m true then w else 0))) = (Fintype.card B : ℝ≥0∞)*w := by
  classical
  obtain ⟨N,hN,E,hE,hfamilies⟩ := f.exists_physical_coordinate_signed_side_mass
    hn C hC hCc hK hreg J hJ hdis hfront T E₀ hE₀ hTE hsource himage
  refine ⟨N,hN,E,hE,?_⟩
  intro p hp hpE
  obtain ⟨hB,O,q,t,hO,hpO,hpair,hbranches,hfull,hgerm,hcoordinate⟩ := hfamilies p hp hpE
  let := hB.fintype
  refine ⟨hB,?_⟩
  intro e c d u v η hpc hc0 hcaxis hcre hη huv hcenter htarget hoff
  obtain ⟨V,σ,hV,hpV,hVsub,hnegative,hpositive,hzero,hmass⟩ := hcoordinate c hpc hc0 hcaxis
  obtain ⟨_M,_hM,m,_hmBound,hm,_hlevels⟩ := MCWDClassification.actual_signed_bank_sheet_constancy
    hC hK (f.analyticOnNhd_regularSet.mono hreg) (fun z _ => f.not_eventually_const hn z)
    e d u v η hη huv htarget hoff
  have hu : u ∈ Icc u v := ⟨le_rfl,huv⟩
  have hbound (s : Bool) : m s ≤ (N : ℕ∞) := by
    rw [←hm s η hη le_rfl u hu]
    exact hN _
  have htarget0 : MCWDClassification.inverseAxisOffsetCoord d 0 u ∈ e.target :=
    htarget 0 (by simpa using hη.le) u hu
  let F := fun (s : Bool) (h : ℝ) => MCWDClassification.inverseAxisBank e d (if s then h else -h) u
  have hF0 (s : Bool) : F s 0 = p := by
    cases s <;> simpa only [F,Bool.false_eq_true,ite_false,ite_true,neg_zero] using hcenter.symm
  have hcont (s : Bool) : ContinuousAt (F s) 0 := by
    have hcoord : Continuous (fun h : ℝ => MCWDClassification.inverseAxisOffsetCoord d (if s then h else -h) u) := by
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      all_goals unfold MCWDClassification.inverseAxisOffsetCoord;fun_prop
    have hc := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds htarget0)
    have hc' : ContinuousAt e.symm (MCWDClassification.inverseAxisOffsetCoord d (if s then (0 : ℝ) else -0) u) := by
      simpa only [neg_zero,ite_self] using hc
    exact ContinuousAt.comp (f := fun h : ℝ => MCWDClassification.inverseAxisOffsetCoord d (if s then h else -h) u)
      (x := 0) hc' hcoord.continuousAt
  have hevent (s : Bool) : ∀ᶠ h in 𝓝 (0 : ℝ),F s h ∈ V :=
    (hcont s).eventually (hV.mem_nhds (hF0 s ▸ hpV))
  obtain ⟨ε,hε,hεV⟩ := Metric.eventually_nhds_iff.mp ((hevent false).and (hevent true))
  let h := min η ε / 2
  have hh : 0 < h := div_pos (lt_min hη hε) (by norm_num)
  have hleη : h ≤ η := by dsimp [h];linarith [min_le_left η ε]
  have hltε : dist h 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hh]
    dsimp [h]
    linarith [min_le_right η ε]
  obtain ⟨hnV,hpV'⟩ := hεV hltε
  have hreal (s : Bool) : (c (F s h)).re = if s then h else -h := by
    rw [hcre]
    have habs : |(if s then h else -h : ℝ)| ≤ η := by cases s <;> simpa [abs_of_pos hh] using hleη
    have ht := htarget (if s then h else -h) habs u hu
    change (e (e.symm (MCWDClassification.inverseAxisOffsetCoord d (if s then h else -h) u))).re = _
    rw [e.right_inv ht]
    exact MCWDClassification.inverseAxisOffsetCoord_re _ _ _
  have hneg : m false = MCWDClassification.fibreMultiplicity f.representative C p +
      ((Finset.univ.filter (fun b => σ b = true)).card : ℕ∞) := by
    rw [←hm false h hh hleη u hu]
    apply hnegative _ hnV
    rw [hreal]
    simpa using neg_neg_of_pos hh
  have hpos : m true = MCWDClassification.fibreMultiplicity f.representative C p +
      ((Finset.univ.filter (fun b => σ b = false)).card : ℕ∞) := by
    rw [←hm true h hh hleη u hu]
    apply hpositive _ hpV'
    rw [hreal]
    simpa using hh
  refine ⟨σ,m,hbound,hm,hneg,hpos,?_,?_⟩
  · intro Ω hΩ hpΩ level hpfront
    exact MCWDClassification.coordinate_layer_frontier_excludes_central_value c
      (MCWDClassification.fibreMultiplicity f.representative C)
      (MCWDClassification.fibreMultiplicity f.representative C p)
      (MCWDClassification.fibreMultiplicity f.representative C p +
        ((Finset.univ.filter (fun b => σ b = true)).card : ℕ∞))
      (MCWDClassification.fibreMultiplicity f.representative C p +
        ((Finset.univ.filter (fun b => σ b = false)).card : ℕ∞))
      level V Ω hV hΩ hnegative hpositive hzero
      (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le) hpV hpΩ hpfront
  intro w
  exact MCWDClassification.canonical_two_side_mass_of_named_branches σ
    (MCWDClassification.fibreMultiplicity f.representative C p) (m false) (m true) N
    (hN p) (hbound false) (hbound true) hneg hpos w
end WanderingDynamics.PlaneMeromorphicMap
