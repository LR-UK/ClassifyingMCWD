module
public import MCWDClassification.PhysicalBoundaryFibreLocalConstancy
public import MCWDClassification.MeromorphicTargetLineSideMass
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version, with no target PolygonalCircle premise.
 On the SAME actual cut and derived good physical image, the FULL
source-boundary count, relative-circle count and ORIGINAL angular-source
count are locally constant. Actual named central/nearby fibres remain
bijective. Every preconnected actual edge avoiding the derived finite
exceptions has ONE finite natural count, without a constant-count input. -/
theorem forwardComponent_physical_boundary_fibre_local_constancy_of_target_lines :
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
    let Q := ((f.representative '' frontier C) ∩ Ω) \ E
    IsLocallyConstant (fun y : Q => (frontier C ∩ f.representative ⁻¹' {(y : ℂ)}).encard) ∧
    IsLocallyConstant (fun y : Q => {p ∈ frontier C ∩ W | f.representative p = (y : ℂ)}.encard) ∧
    IsLocallyConstant (fun y : Q => {p ∈ circleMap 0 R '' Θ | f.representative p = (y : ℂ)}.encard) ∧
    (∀ y ∈ Q,(frontier C ∩ f.representative ⁻¹' {y}).Finite ∧
      ∀ᶠ w in 𝓝 y,w ∈ f.representative '' frontier C →
        Nonempty (↥(frontier C ∩ f.representative ⁻¹' {y}) ≃
          {p : ℂ // p ∈ frontier C ∧ f.representative p = w})) ∧
    ∀ D : Set ℂ,IsPreconnected D → D ⊆ Q →
      ∃ m : ℕ,∀ y ∈ D,
        (frontier C ∩ f.representative ⁻¹' {y}).encard = (m : ℕ∞) ∧
        {p ∈ frontier C ∩ W | f.representative p = y}.encard = (m : ℕ∞) ∧
        {p ∈ circleMap 0 R '' Θ | f.representative p = y}.encard = (m : ℕ∞) := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  obtain ⟨N,hN,E,hE,hseam,hfamilies⟩ := f.forwardComponent_physical_relative_local_side_mass_of_target_lines
    hn hz n hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  let Q := ((f.representative '' frontier C) ∩ Ω) \ E
  have hgeom (y : ℂ) (hy : y ∈ Q) :
      ∃ _hB : (frontier C ∩ f.representative ⁻¹' {y}).Finite,
      ∃ q : ↥(frontier C ∩ f.representative ⁻¹' {y}) → OpenPartialHomeomorph ℂ ℂ,
        (∀ p,(q p : ℂ → ℂ) = f.representative) ∧
        (∀ p : ↥(frontier C ∩ f.representative ⁻¹' {y}),p.val ∈ (q p).source) ∧
        Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
        ∀ p,∀ᶠ w in 𝓝 y,w ∈ f.representative '' (frontier C ∩ (q p).source) ↔
          w ∈ f.representative '' frontier C := by
    obtain ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,_⟩ :=
      hfamilies y hy.1 hy.2
    exact ⟨hB,q,(fun p => (hbranches p).2.1),(fun p => (hbranches p).1),hpair,hgerm⟩
  obtain ⟨hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hKF : IsCompact (frontier C) :=
    hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF : ContinuousOn f.representative (frontier C) :=
    (f.analyticOnNhd_regularSet.mono (frontier_subset_closure.trans hreg)).continuousOn
  have hLC := MCWDClassification.physical_boundary_fibre_encard_isLocallyConstant
    hKF hF (Q := Q) (fun _ hy => hy.1.1) hgeom
  have hident (y : Q) :
      (frontier C ∩ f.representative ⁻¹' {(y : ℂ)} =
        {p ∈ frontier C ∩ W | f.representative p = (y : ℂ)}) ∧
      (frontier C ∩ f.representative ⁻¹' {(y : ℂ)} =
        {p ∈ circleMap 0 R '' Θ | f.representative p = (y : ℂ)}) := by
    apply f.forwardComponent_relative_boundary_fibre_eq_original_angular_fibre
      hn hz n hΩ hΩk hΩV a hR y y.property.1.2
    intro heq
    exact y.property.2 (heq.symm ▸ hseam)
  have hrelLC : IsLocallyConstant
      (fun y : Q => {p ∈ frontier C ∩ W | f.representative p = (y : ℂ)}.encard) := by
    have heq : (fun y : Q => {p ∈ frontier C ∩ W | f.representative p = (y : ℂ)}.encard) =
        (fun y : Q => (frontier C ∩ f.representative ⁻¹' {(y : ℂ)}).encard) := by
      funext y
      exact congrArg Set.encard (hident y).1.symm
    rw [heq]
    exact hLC
  have hangLC : IsLocallyConstant
      (fun y : Q => {p ∈ circleMap 0 R '' Θ | f.representative p = (y : ℂ)}.encard) := by
    have heq : (fun y : Q => {p ∈ circleMap 0 R '' Θ | f.representative p = (y : ℂ)}.encard) =
        (fun y : Q => (frontier C ∩ f.representative ⁻¹' {(y : ℂ)}).encard) := by
      funext y
      exact congrArg Set.encard (hident y).2.symm
    rw [heq]
    exact hLC
  refine ⟨N,hN,E,hE,hseam,hLC,hrelLC,hangLC,?_,?_⟩
  · intro y hy
    obtain ⟨hB,q,hq,hpq,hpair,hgerm⟩ := hgeom y hy
    exact ⟨hB,MCWDClassification.eventually_named_physical_boundary_fibre_equiv
      hKF hF hB q hq hpq hpair hgerm⟩
  · intro D hD hDQ
    by_cases hne : D.Nonempty
    · obtain ⟨y₀,hy₀⟩ := hne
      obtain ⟨hB,_⟩ := hgeom y₀ (hDQ hy₀)
      obtain ⟨m,hm⟩ := hB.exists_encard_eq_coe
      refine ⟨m,?_⟩
      intro y hy
      have hf : (frontier C ∩ f.representative ⁻¹' {y}).encard = (m : ℕ∞) :=
        (MCWDClassification.locally_constant_restriction_eq_on_preconnected
          (k := fun v : ℂ => (frontier C ∩ f.representative ⁻¹' {v}).encard)
          (Q := Q) (D := D) hLC hD hDQ hy hy₀).trans hm
      have hr := hident ⟨y,hDQ hy⟩
      exact ⟨hf,(congrArg Set.encard hr.1.symm).trans hf,(congrArg Set.encard hr.2.symm).trans hf⟩
    · exact ⟨0,fun y hy => False.elim (hne ⟨y,hy⟩)⟩
end WanderingDynamics.PlaneMeromorphicMap
