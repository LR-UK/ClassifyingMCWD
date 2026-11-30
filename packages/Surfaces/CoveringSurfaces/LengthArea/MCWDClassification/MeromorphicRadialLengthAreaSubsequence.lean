module
public import MCWDClassification.MeromorphicMovingCutPositiveEnergy
public import MCWDClassification.BolschWeightedRadialExhaustibility

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace WanderingDynamics.PlaneMeromorphicMap

/-- Bolsch's length/area subsequence for ACTUAL marked Fatou-preimage radial
cuts above a relatively compact open target piece. The actual spherical
density, finite cut energies, positive initial area, moving-boundary
measurability, polar estimates and area increments are all derived from the
map data. No properness, finite TOTAL area, arbitrary exhaustion witness or
length/area ratio conclusion is assumed. Every selected actual length is
finite and the radii avoid the prescribed null set. Analytic-cut regularity
and the Ahlfors covering-surface estimate remain separate obligations. -/
theorem forwardComponent_radial_length_area_subsequence
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let δ := NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a, δ w ^ 2
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let δ := NoWanderingDomains.sphericalDeriv
    (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  obtain ⟨hm, hfinite⟩ := f.forwardComponent_target_radial_cut_energy_finite
    hn hz n hΩ hΩk hΩV a
  have heq (R : ℝ) :
      (∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) R) a, (ρ w ^ 2).toReal) =
      ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) R) a, δ w ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hW.inter isOpen_ball).connectedComponentIn.measurableSet]
      with w hw
    have hwU : w ∈ U := (connectedComponentIn_subset _ _ hw).1.1
    have hδ : 0 ≤ δ w := norm_nonneg _
    simp only [ρ, indicator_of_mem hwU, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ]
  obtain ⟨R, hR, hpos⟩ := f.forwardComponent_target_exists_positive_radial_cut_energy
    hn hz n hΩ hΩk hΩV ha
  have hp : 0 < ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) R) a, (ρ w ^ 2).toReal := by
    rw [heq]
    exact hpos
  obtain ⟨r, hr, htop, hlim⟩ := MCWDClassification.bolsch_weighted_radial_length_area_subsequence
    hW a 0 hm hfinite hR hp N hN
  refine ⟨r, fun k => ⟨hR.trans_le (hr k).1, (hr k).2.1, (hr k).2.2.1⟩, htop, ?_⟩
  convert hlim using 1
  funext k
  congr 1
  exact (heq (r k)).symm

end WanderingDynamics.PlaneMeromorphicMap
