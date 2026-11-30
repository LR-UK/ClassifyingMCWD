module
public import MCWDClassification.Prop52RecenteredDeckDisplacement
public import MCWDClassification.Prop52StripLocalDisplacement
public import MCWDClassification.FuchsianCommutatorBackstep

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification
universe u

/-- Two points with a uniformly sized coordinate disc can be identified
only by a deck map commuting with the short translation. This is the
precise-invariance step of the classical strip collar argument. -/
theorem prop52_exists_local_chart_overlap_commutation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
      (e : OpenPartialHomeomorph ℂ ℂ), e.source = ball (0 : ℂ) 1 →
      DifferentiableOn ℂ e.symm e.target →
      ∀ (γ δ : discDeckGroup p), γ ≠ 1 →
      ∀ (a b : unitDisc), δ.val.val a = b →
      ∀ (ρ t : ℝ), 0 < ρ → 0 < t → t < ρ → t/ρ < ε →
      ball (e a) ρ ⊆ e.target → ball (e b) ρ ⊆ e.target →
      e (γ.val.val a) = e a+(t : ℂ) →
      e (γ.val.val b) = e b+(t : ℂ) → Commute γ.val δ.val := by
  obtain ⟨ε,hε,hcomm⟩ := prop52_exists_recentered_deck_displacement_commutation
  refine ⟨ε,hε,?_⟩
  intro M _ _ _ _ p e hs hi γ δ hγ a b hab ρ t hρ ht htρ hsmall hba hbb hta htb
  obtain ⟨r,hra,hr0⟩ := prop52_exists_discAut_recenter a
  let s : DiscAut := r*δ.val⁻¹
  have hsb : s.val b = discZero := by
    change r.val (δ.val.val.symm b) = discZero
    rw [←hab,δ.val.val.symm_apply_apply,hra]
  have hga := prop52_chart_translation_recentered_displacement_le
    e hs hi a (e a) rfl ρ t hρ ht htρ hba r γ.val hra hta
  have hgb := prop52_chart_translation_recentered_displacement_le
    e hs hi b (e b) rfl ρ t hρ ht htρ hbb s γ.val hsb htb
  let f : discDeckGroup p := δ⁻¹*γ*δ
  have hf : f ≠ 1 := by
    intro hh
    apply hγ
    have hh' := congrArg (fun g : discDeckGroup p => δ*g*δ⁻¹) hh
    simpa [f,mul_assoc] using hh'
  have hsmallγ : ‖((r*γ.val*r⁻¹).val discZero : ℂ)‖ < ε := by
    change ‖(r.val (γ.val.val (r.val.symm discZero)) : ℂ)‖ < ε
    rw [hr0]
    exact hga.trans_lt hsmall
  have hsmallf : ‖((r*f.val*r⁻¹).val discZero : ℂ)‖ < ε := by
    change ‖(r.val (δ.val.val.symm (γ.val.val (δ.val.val (r.val.symm discZero)))) : ℂ)‖ < ε
    rw [hr0,hab]
    exact hgb.trans_lt hsmall
  have hc := hcomm M p r γ f hγ hf hsmallγ hsmallf
  exact fuchsian_commute_of_commuting_conjugate (discDeckClosedSubgroup p)
    ⟨discDeckGroup_discrete p,discDeckGroup_torsionFree p⟩ γ δ hc
end MCWDClassification
