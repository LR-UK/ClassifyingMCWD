module
public import MCWDClassification.MeromorphicTargetLineLocalSideIntegral
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version, with no target PolygonalCircle premise.
 Retain the chart and interval ACTUALLY CONSTRUCTED by the frozen local
canonical side-integral theorem. This smaller cover interface forgets no
source multiplicity: its interval still carries the FULL original angular
fibre count. No alternate chart or radius is selected. -/
theorem forwardComponent_local_side_chart_cover_data_of_target_lines :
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
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
      ∀ y₀ ∈ (f.representative '' frontier C) ∩ Ω, y₀ ∉ E →
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ε : ℝ),
        y₀ ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        e y₀ = 0 ∧ (∀ w ∈ e.source,w ∈ f.representative '' frontier C ↔ (e w).re = 0) ∧
        0 < ε ∧ (∀ v ∈ Ioo (-ε) ε,(v : ℂ)*Complex.I ∈ e.target ∧ e.symm ((v : ℂ)*Complex.I) ∈ Ω) ∧
        ∀ v ∈ Ioo (-ε) ε,
          {p ∈ circleMap 0 R '' Θ | f.representative p = e.symm ((v : ℂ)*Complex.I)}.encard =
            (frontier C ∩ f.representative ⁻¹' {y₀}).encard := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  obtain ⟨N,hN,E,hE,hseam,hfamilies⟩ := f.forwardComponent_physical_local_side_integral_of_target_lines
    hn hz n hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  refine ⟨N,hN,E,hE,hseam,?_⟩
  intro y₀ hy hyE
  obtain ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hleft,hright,hedge,hmass,ε,hε,hI,_,_,hcount,_⟩ :=
    hfamilies y₀ hy hyE
  refine ⟨e,ε,hye,he,hei,he0,haxis,hε,?_,hcount⟩
  intro v hv
  exact ⟨(hI v hv).1,(hPsub (hI v hv).2.1).1.2⟩
end WanderingDynamics.PlaneMeromorphicMap
