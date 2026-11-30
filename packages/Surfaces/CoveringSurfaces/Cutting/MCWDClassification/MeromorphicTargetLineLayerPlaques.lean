module
public import MCWDClassification.CanonicalLayerPlaqueGeometry
public import MCWDClassification.MeromorphicTargetLineSideMass
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology BigOperators ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version: no target PolygonalCircle premise.
 On the SAME actual radial cut, canonical weighted layers have derived
exact local occupied-side sets and frontiers at every regular physical
edge value. All source branches and their Boolean side labels are retained.
A missing edge may have both sides occupied; the formula preserves this. -/
theorem forwardComponent_canonical_layer_local_boundary_geometry_of_target_lines :
    ∀
    (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L : Finset (Set ℂ)) (_hcover : frontier Ω ⊆ ⋃ B ∈ L,B)
    (_hL : ∀ B ∈ L,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P₀ : Set ℂ) (_hP₀ : P₀.Finite)
    (_harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P₀),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P₀)) p)
    (_havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (_ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {R : ℝ} (_hR : 0 < R) (_haR : ‖a‖ < R)
    (_hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (_hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere 0 R).Finite)
    (J : Finset (Set ℂ)) (_hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (_hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (_hfront : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) = ⋃ A ∈ J,A),
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let v := MCWDClassification.fibreMultiplicity f.representative C
    ∃ N : ℕ,(∀ y : ℂ,v y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
      ∀ y₀ ∈ (f.representative '' frontier C) ∩ Ω,y₀ ∉ E →
      let B := frontier C ∩ f.representative ⁻¹' {y₀}
      ∃ hB : B.Finite,
      let := hB.fintype
      ∃ (σ : B → Bool) (P : MCWDClassification.TwoSidedCurvePlaque (f.representative '' frontier C) y₀),
        P.neighborhood ⊆ Ω ∧ IsConnected P.lower ∧ IsConnected P.upper ∧
        let base := v y₀
        let left := base + ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)
        let right := base + ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)
        (∀ x ∈ P.lower,v x = left) ∧ (∀ x ∈ P.upper,v x = right) ∧
        (∀ x ∈ (f.representative '' frontier C) ∩ P.neighborhood,v x = base) ∧
        ∀ level : ℕ∞,
          (Ω ∩ {x | level ≤ v x}) ∩ P.neighborhood =
            (if level ≤ base then P.neighborhood else
              (if level ≤ left then P.lower else ∅) ∪ (if level ≤ right then P.upper else ∅)) ∧
          frontier (Ω ∩ {x | level ≤ v x}) ∩ P.neighborhood =
            if ¬ level ≤ base ∧ (level ≤ left ∨ level ≤ right) then
              (f.representative '' frontier C) ∩ P.neighborhood else ∅ := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let v := MCWDClassification.fibreMultiplicity f.representative C
  obtain ⟨N,hN,E,hE,hseam,hfamilies⟩ :=
    f.forwardComponent_physical_relative_local_side_mass_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  refine ⟨N,hN,E,hE,hseam,?_⟩
  intro y₀ hy hyE
  obtain ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hleft,hright,hedge,_hBrel,_hBangular,_hmass⟩ :=
      hfamilies y₀ hy hyE
  let := hB.fintype
  have hPΩ : P.neighborhood ⊆ Ω := fun _ h => (hPsub h).1.2
  refine ⟨hB,σ,P,hPΩ,hLconn,hRconn,hleft,hright,hedge,?_⟩
  intro level
  let base := v y₀
  let left := base + ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)
  let right := base + ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)
  have hbl : base ≤ left := le_add_of_nonneg_right bot_le
  have hbr : base ≤ right := le_add_of_nonneg_right bot_le
  have hset := P.superlevel_inter_neighborhood v base left right level hedge hleft hright hbl hbr
  have hfr := P.superlevel_frontier_inter_neighborhood v base left right level hedge hleft hright hbl hbr
  constructor
  · rw [inter_comm Ω,inter_assoc,inter_eq_self_of_subset_right hPΩ]
    exact hset
  · have hΩfr : frontier (Ω ∩ {x | level ≤ v x}) ∩ Ω = frontier {x | level ≤ v x} ∩ Ω := by
      simpa only [inter_comm Ω] using frontier_inter_open_inter (s := {x | level ≤ v x}) hΩ
    have hΩfr' := congrArg (fun T => T ∩ P.neighborhood) hΩfr
    simp only [inter_assoc,inter_eq_self_of_subset_right hPΩ] at hΩfr'
    rw [hΩfr']
    exact hfr
end WanderingDynamics.PlaneMeromorphicMap
