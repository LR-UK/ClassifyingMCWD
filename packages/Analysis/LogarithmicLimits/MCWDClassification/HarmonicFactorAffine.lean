module
public import MCWDClassification.LocalHarmonicComposition
public import MCWDClassification.AffineFromSecondDerivative
public import MCWDClassification.HarmonicAffineContinuation

@[expose] public section
open Set Function Filter Topology InnerProductSpace
noncomputable section
namespace MCWDClassification

/-- The local affine conclusion once the paper's regular-point factor has
been constructed. Surjectivity onto the coordinate interval lets the local
chain-rule conclusion apply at every value of that interval. -/
theorem local_affine_relation_of_harmonic_factor
    (u v : ℂ → ℝ) (α : ℝ → ℝ) (V : Set ℂ) (I : Set ℝ)
    (hV : IsOpen V) (hI : IsOpen I) (hIc : IsConnected I)
    (hm : MapsTo u V I) (hs : SurjOn u V I)
    (hu : HarmonicOnNhd u V) (hv : HarmonicOnNhd v V)
    (hα : DifferentiableOn ℝ α I) (hα' : DifferentiableOn ℝ (deriv α) I)
    (hfac : EqOn v (α ∘ u) V)
    (hreg : ∀ z ∈ V, fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    ∃ a b : ℝ, EqOn v (fun z => a * u z + b) V := by
  have hzero : ∀ t ∈ I, deriv (deriv α) t = 0 := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := hs ht
    rw [← hzt]
    have heq : v =ᶠ[𝓝 z] α ∘ u := by
      filter_upwards [hV.mem_nhds hz] with w hw
      exact hfac hw
    have hc : HarmonicAt (α ∘ u) z := (harmonicAt_congr_nhds heq).mp (hv z hz)
    exact second_deriv_eq_zero_of_local_harmonic_factor α u z V I hV hI hz hm hα
      ((hα' (u z) (hm hz)).differentiableAt (hI.mem_nhds (hm hz))) hu hc (hreg z hz)
  obtain ⟨a, b, hab⟩ := affine_on_of_second_deriv_eq_zero α I hI hIc hα hα' hzero
  exact ⟨a, b, fun z hz => (hfac hz).trans (hab (u z) (hm hz))⟩

/-- Complete continuation of the local-factor argument across a connected
plane domain. Constructing the smooth factor on a regular neighbourhood is
still required; no affine relation is assumed among the inputs. -/
theorem affine_relation_of_local_harmonic_factor
    (u v : ℂ → ℝ) (α : ℝ → ℝ) (U V : Set ℂ) (I : Set ℝ)
    (hU : IsPreconnected U) (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hI : IsOpen I) (hIc : IsConnected I) (hm : MapsTo u V I) (hs : SurjOn u V I)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hα : DifferentiableOn ℝ α I) (hα' : DifferentiableOn ℝ (deriv α) I)
    (hfac : EqOn v (α ∘ u) V)
    (hreg : ∀ z ∈ V, fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    ∃ a b : ℝ, EqOn v (fun z => a * u z + b) U := by
  obtain ⟨a, b, hab⟩ := local_affine_relation_of_harmonic_factor u v α V I hV hI hIc hm hs
    (fun z hz => hu z (hVU hz)) (fun z hz => hv z (hVU hz)) hα hα' hfac hreg
  obtain ⟨x, hx⟩ := hVne
  refine ⟨a, b, harmonic_affine_eqOn_of_local_eq hu hv hU (hVU hx) a b ?_⟩
  filter_upwards [hV.mem_nhds hx] with z hz
  exact hab hz

end MCWDClassification
