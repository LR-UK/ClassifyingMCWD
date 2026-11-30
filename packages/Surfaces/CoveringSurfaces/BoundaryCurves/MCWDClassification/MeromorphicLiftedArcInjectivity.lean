module
public import MCWDClassification.EmbeddedArcMapInjectivity
public import MCWDClassification.MeromorphicRadialCutArea
public import MCWDClassification.MeromorphicCountableCriticalValues

@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Every ACTUAL embedded source arc lying over one retained embedded
noncritical target cut is mapped injectively. Source regularity and
critical avoidance are derived from the original marked radial preimage.
No properness or injectivity of the ambient map is an input. -/
theorem forwardComponent_lifted_embedded_arc_injective
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A S : Set ℂ) (p q r s : ℂ)
    (hA : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph r) (EremenkosConjecture.complexPlaneHomeomorph s))
    (hS : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' S)
      (EremenkosConjecture.complexPlaneHomeomorph p) (EremenkosConjecture.complexPlaneHomeomorph q))
    (havoid : Disjoint A (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    S ⊆ closure C ∩ f.representative ⁻¹' A → InjOn f.representative S := by
  dsimp only
  intro hSK
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclWU : closure W ⊆ U := by
    change closure ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ⊆ U
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV]
    exact inter_subset_left
  have hSU : S ⊆ U := fun x hx => hclWU (closure_mono hCW (hSK hx).1)
  have hregular : S ⊆ f.regularSet := by
    intro x hx
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) (hSU hx)) 0
  apply MCWDClassification.analytic_map_between_embedded_arcs_injective
    EremenkosConjecture.complexPlaneHomeomorph hS hA
  · intro x hx
    exact f.analyticOnNhd_regularSet x (hregular hx)
  · intro x hx hzero
    exact disjoint_left.mp havoid (hSK hx).2 ⟨x,⟨hSU hx,hzero⟩,rfl⟩
  · intro x hx
    exact (hSK hx).2

end WanderingDynamics.PlaneMeromorphicMap
