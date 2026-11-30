module
public import MCWDClassification.UnobstructedPeripheralFrontierCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- An unchanged ORIGINAL peripheral open edge, outside the actual closed
obstacle, has no relative-target frontier transitions on the inner boundary.
The neighborhood is derived from relative physical-edge openness and actual
frontier support; no peripheral neighborhood or transition premise is assumed. -/
theorem retained_peripheral_edge_excludes_relative_transition
    {S Ω W K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K)
    (hsupport : frontier W ⊆ S) (γ : ℝ → S) {a b t : ℝ}
    (hopen : IsOpen (γ '' Ioo a b)) (ht : t ∈ Ioo a b)
    (hper : ∀ u ∈ Ioo a b,(γ u : ℂ) ∈ frontier Ω)
    (hpK : (γ t : ℂ) ∉ K) (hpA : (γ t : ℂ) ∈ frontier (W \ K)) :
    (⟨(γ t : ℂ),hpA⟩ : frontier (W \ K)) ∉
      closure ((Subtype.val : frontier (W \ K) → ℂ) ⁻¹' Ω) := by
  obtain ⟨N,hN,hNeq⟩ := isOpen_induced_iff.mp hopen
  have hpN : (γ t : ℂ) ∈ N := by
    have hh : γ t ∈ γ '' Ioo a b := ⟨t,ht,rfl⟩
    rwa [← hNeq] at hh
  have hgerm : ∀ᶠ z in 𝓝 (γ t : ℂ),z ∈ frontier (W \ K) → z ∉ Ω := by
    filter_upwards [hN.mem_nhds hpN,frontier_sdiff_closed_eventually_eq_frontier hK (γ t : ℂ) hpK] with z hzN hzfront
    intro hzA
    have hzS := hsupport (hzfront.mp hzA)
    have hzarc : (⟨z,hzS⟩ : S) ∈ γ '' Ioo a b := by
      rw [← hNeq]
      exact hzN
    obtain ⟨u,hu,huz⟩ := hzarc
    have hzper : z ∈ frontier Ω := by
      have hh := hper u hu
      rwa [show (γ u : ℂ) = z from congrArg Subtype.val huz] at hh
    exact (hΩ.frontier_eq ▸ hzper).2
  let p : frontier (W \ K) := ⟨γ t,hpA⟩
  have hc : ContinuousAt (Subtype.val : frontier (W \ K) → ℂ) p := continuous_subtype_val.continuousAt
  have hev : ∀ᶠ z : frontier (W \ K) in 𝓝 p,(z : ℂ) ∉ Ω :=
    (hc.eventually hgerm).mono (fun z hz => hz z.property)
  intro hpcl
  obtain ⟨z,hz,hzΩ⟩ := mem_closure_iff_nhds.mp hpcl _ hev
  exact hz hzΩ
end MCWDClassification
