module
public import MCWDClassification.FiniteAnalyticArcRadialTransversality
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import MCWDClassification.MeromorphicPolygonalCriticalRadii

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A closed target carrier inside the same compact target closure has a
compact full inverse-image intersection with each source circle. This uses
the actual Fatou boundary/closure theorem, not properness of the full map. -/
theorem forwardComponent_closed_target_circle_preimage_compact
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    {A : Set ℂ} (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (r : ℝ) :
    IsCompact (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' A) ∩ sphere 0 r) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let F := FunctionTheory.meromorphicSphereValue f.representative
  have hAc : IsCompact A := hΩk.of_isClosed_subset hA hAΩ
  have hFc : IsClosed (F ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' A)) :=
    (hAc.image OnePoint.continuous_coe).isClosed.preimage
      (FunctionTheory.continuous_meromorphicSphereValue f.normal)
  have hreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have heq : ((U ∩ f.representative ⁻¹' A) ∩ sphere 0 r) =
      (closure W ∩ sphere 0 r) ∩ F ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' A) := by
    ext p
    constructor
    · rintro ⟨⟨hpU,hpA⟩,hpr⟩
      have hpcl : p ∈ closure W := by
        rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV]
        exact ⟨hpU,hAΩ hpA⟩
      refine ⟨⟨hpcl,hpr⟩,?_⟩
      change FunctionTheory.meromorphicSphereValue f.representative p ∈ (((↑) : ℂ → OnePoint ℂ) '' A)
      rw [FunctionTheory.meromorphicSphereValue_of_analytic (hreg hpU)]
      exact ⟨f.representative p,hpA,rfl⟩
    · rintro ⟨⟨hpcl,hpr⟩,hpF⟩
      have hpU : p ∈ U := by
        rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpcl
        exact hpcl.1
      change FunctionTheory.meromorphicSphereValue f.representative p ∈ (((↑) : ℂ → OnePoint ℂ) '' A) at hpF
      rw [FunctionTheory.meromorphicSphereValue_of_analytic (hreg hpU)] at hpF
      obtain ⟨v,hv,he⟩ := hpF
      have hpA : f.representative p ∈ A := OnePoint.coe_injective he ▸ hv
      exact ⟨⟨hpU,hpA⟩,hpr⟩
  rw [heq]
  exact ((isCompact_sphere (0 : ℂ) r).inter_left isClosed_closure).inter_right hFc

/-- Finitely many FIXED ordinary target analytic arc carriers have one
constructed null exceptional radius set. The finite endpoint set is
allowed, and its full source preimages are avoided on every good circle.
All source charts, transversality and finite full circle intersections are
proved from the actual meromorphic map. No source atlas is supplied. -/
theorem forwardComponent_finite_target_arcs_null_transverse_radii
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (arcs : Finset (Set ℂ)) (P : Set ℂ) (hP : P.Finite)
    (hclosed : ∀ A ∈ arcs, IsClosed A)
    (hsub : ∀ A ∈ arcs, A ⊆ closure Ω)
    (harcs : ∀ A ∈ arcs, ∀ y ∈ A \ P,
      FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : ∀ A ∈ arcs, Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let U := (f.forwardComponent z n : Set ℂ)
    ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ r, r ∉ N → ∀ A ∈ arcs,
        ((U ∩ f.representative ⁻¹' A) ∩ sphere 0 r).Finite ∧
        ∀ p ∈ (U ∩ f.representative ⁻¹' A) ∩ sphere 0 r,
          f.representative p ∉ P ∧
          MCWDClassification.RadialTransverseAnalyticArcAt
            (U ∩ f.representative ⁻¹' (A \ P)) p := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let pull := fun A : Set ℂ => U ∩ f.representative ⁻¹' (A \ P)
  have hUreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hpull : ∀ A ∈ arcs, ∀ p ∈ pull A,
      FunctionTheory.HasRegularAnalyticArcAt (pull A) p := by
    intro A hA p hp
    have hd : deriv f.representative p ≠ 0 := by
      intro he
      exact disjoint_left.mp (havoid A hA) hp.2.1 ⟨p,⟨hp.1,he⟩,rfl⟩
    exact MCWDClassification.hasRegularAnalyticArcAt_restricted_preimage_noncritical
      (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hUreg)
      hp.1 hd (harcs A hA _ hp.2)
  have hfamily : ∀ S ∈ arcs.image pull, ∀ p ∈ S,
      FunctionTheory.HasRegularAnalyticArcAt S p := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hS
    exact hpull A hA
  obtain ⟨B,hB,hzero,htrans⟩ :=
    MCWDClassification.finite_regular_analytic_arcs_null_radial_transversality _ hfamily
  let E := (fun w : ℂ => dist w 0) '' (closure W ∩ f.representative ⁻¹' P)
  have hE : volume E = 0 :=
    f.forwardComponent_target_corner_radii_null hn hz n Ω hΩk hΩV hP
  refine ⟨B ∪ E,measure_union_null hB hE,Or.inl hzero,?_⟩
  intro r hr A hA
  have hdata : ∀ p ∈ (U ∩ f.representative ⁻¹' A) ∩ sphere 0 r,
      f.representative p ∉ P ∧
      MCWDClassification.RadialTransverseAnalyticArcAt (pull A) p := by
    intro p hp
    have hpcl : p ∈ closure W := by
      rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV]
      exact ⟨hp.1.1,hsub A hA hp.1.2⟩
    have hpP : f.representative p ∉ P := by
      intro hhit
      apply hr
      exact Or.inr ⟨p,⟨hpcl,hhit⟩,hp.2⟩
    refine ⟨hpP,htrans r (fun h => hr (Or.inl h)) (pull A)
      (Finset.mem_image.mpr ⟨A,hA,rfl⟩) p ⟨hp.1.1,hp.1.2,hpP⟩ ?_⟩
    simpa only [mem_sphere,dist_zero_right] using hp.2
  refine ⟨?_,hdata⟩
  apply MCWDClassification.compact_finite_of_radial_transverse_analytic_arcs
    (S := pull A)
    (f.forwardComponent_closed_target_circle_preimage_compact hn hz n hΩk hΩV
      (hclosed A hA) (hsub A hA) r) r inter_subset_right
  exact fun p hp => (hdata p hp).2

end WanderingDynamics.PlaneMeromorphicMap


