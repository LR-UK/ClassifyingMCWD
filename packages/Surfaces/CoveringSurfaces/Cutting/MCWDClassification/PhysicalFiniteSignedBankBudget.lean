module
public import MCWDClassification.PhysicalSignedBankRectangleMass
public import MCWDClassification.FiniteNamedSignedLayerBudget
public import MCWDClassification.CircleSeamFibreAccounting
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology BigOperators ENNReal
universe u
namespace WanderingDynamics.PlaneMeromorphicMap
/-- ACTUAL finite physical-bank charge bound. Ordinary retained axes,
rectangle placement and actual frontier/occupied-bank points derive ALL
sheet counts, branch labels and the finite selection implication. Neither
side counts nor a metric-budget conclusion is assumed. The right side is
the full actual source-boundary multiplicity, with both signs preserved;
the native circle-length theorem identifies it with the original circleL. -/
theorem exists_physical_finite_signed_bank_budget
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
    ∃ E : Set ℂ,E.Finite ∧ ∀ (ι : Type u) [Fintype ι],
      ∀ (p : ι → ℂ),(∀ i,p i ∈ f.representative '' frontier C) → (∀ i,p i ∉ E) →
      ∀ (Ω : Set ℂ),IsOpen Ω → (∀ i,p i ∈ Ω) →
      ∀ (e c : ι → OpenPartialHomeomorph ℂ ℂ) (d u v η : ι → ℝ),
        (∀ i,p i ∈ (c i).source) → (∀ i,c i (p i) = 0) →
        (∀ i,∀ w ∈ (c i).source,w ∈ f.representative '' frontier C ↔ (c i w).re = 0) →
        (∀ i,∀ w,(c i w).re = (e i w).re) →
        (∀ i,0 < η i) → (∀ i,u i ≤ v i) →
        (∀ i,p i = MCWDClassification.inverseAxisBank (e i) (d i) 0 (u i)) →
        (∀ i,∀ h : ℝ,|h| ≤ η i → ∀ t ∈ Icc (u i) (v i),
          MCWDClassification.inverseAxisOffsetCoord (d i) h t ∈ (e i).target) →
        (∀ i,∀ h : ℝ,0 < |h| → |h| ≤ η i → ∀ t ∈ Icc (u i) (v i),
          MCWDClassification.inverseAxisBank (e i) (d i) h t ∉ f.representative '' frontier C) →
        ∀ (w : ι → ℝ≥0∞) (selected : ℕ → Finset (ι × Bool)),
          (∀ k ∈ Finset.range N,∀ z ∈ selected k,
            p z.1 ∈ frontier (Ω ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∧
            ∃ h t : ℝ,0 < h ∧ h ≤ η z.1 ∧ t ∈ Icc (u z.1) (v z.1) ∧
              MCWDClassification.inverseAxisBank (e z.1) (d z.1) (if z.2 then h else -h) t ∈
                Ω ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) →
          (∑ k ∈ Finset.range N,∑ z ∈ selected k,w z.1) ≤
            ∑ i : ι,((frontier C ∩ f.representative ⁻¹' {p i}).encard : ℝ≥0∞)*w i := by
  classical
  obtain ⟨N,hN,E,hE,hpoint⟩ := f.exists_physical_signed_bank_rectangle_mass
    hn C hC hCc hK hreg J hJ hdis hfront T E₀ hE₀ hTE hsource himage
  refine ⟨N,hN,E,hE,?_⟩
  intro ι inst p hp hpE Ω hΩ hpΩ e c d u v η hpc hc0 hcaxis hcre hη huv hcenter htarget hoff w selected hselected
  let B := fun i : ι => frontier C ∩ f.representative ⁻¹' {p i}
  have hex (i : ι) := hpoint (p i) (hp i) (hpE i)
  choose hB hprofiles using hex
  let (i : ι) : Fintype (B i) := (hB i).fintype
  have hlocal (i : ι) := hprofiles i (e i) (c i) (d i) (u i) (v i) (η i)
    (hpc i) (hc0 i) (hcaxis i) (hcre i) (hη i) (huv i) (hcenter i) (htarget i) (hoff i)
  choose σ m hbound hcount hneg hpos hLayerExcludes hmass using hlocal
  have hcharge : ∀ k ∈ Finset.range N,∀ z ∈ selected k,
      ¬ (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C (p z.1) ∧
        (k+1 : ℕ∞) ≤ if z.2 then m z.1 true else m z.1 false := by
    intro k hk z hz
    obtain ⟨hpf,h,t,hh,hle,ht,hoccupied⟩ := hselected k hk z hz
    refine ⟨hLayerExcludes z.1 Ω hΩ (hpΩ z.1) (k+1) hpf,?_⟩
    have hm := hcount z.1 z.2 h hh hle t ht
    have hleCount : (k+1 : ℕ∞) ≤ m z.1 z.2 := hm ▸ hoccupied.2
    cases hs : z.2 <;> simpa only [hs,Bool.false_eq_true,ite_false,ite_true] using hleCount
  have hbudget := MCWDClassification.finite_named_signed_layer_budget
    (fun i => ↥(B i)) σ
    (fun i => MCWDClassification.fibreMultiplicity f.representative C (p i))
    (fun i => m i false) (fun i => m i true) N (fun i => hN (p i))
    (fun i => hbound i false) (fun i => hbound i true) hneg hpos w selected hcharge
  refine hbudget.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun n : ℝ≥0∞ => n*w i) (MCWDClassification.finite_named_fibre_card_toENNReal (hB i))
end WanderingDynamics.PlaneMeromorphicMap
