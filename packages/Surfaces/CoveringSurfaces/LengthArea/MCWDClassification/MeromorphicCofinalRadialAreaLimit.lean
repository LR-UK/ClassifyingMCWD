module
public import MCWDClassification.MeromorphicRadialCutExhaustion
public import MCWDClassification.MeromorphicNonproperRegularExhaustion
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Along ANY cofinal radial sequence the SAME actual source-cut areas
exhaust the marked preimage area. Radii need not be monotone, so this can
be applied to the original length/area sequence without reselecting it.
Finite radial energies are derived before replacing them by ofReal. -/
theorem forwardComponent_cofinal_radial_area_iSup
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let G := connectedComponentIn W a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    (∫⁻ w in G,ENNReal.ofReal (δ w ^ 2)) =
      ⨆ k,ENNReal.ofReal (∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) (r k)) a,δ w ^ 2) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let G := connectedComponentIn W a
  let C := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  have hCm : Monotone C := fun R S h => connectedComponentIn_mono a
    (fun _ hw => ⟨hw.1,ball_subset_ball h hw.2⟩)
  have hdir : Directed (· ⊆ ·) (fun k => C (r k)) := by
    intro i j
    obtain ⟨k,hk⟩ := (hr.eventually (eventually_ge_atTop (max (r i) (r j)))).exists
    exact ⟨k,hCm ((le_max_left _ _).trans hk),hCm ((le_max_right _ _).trans hk)⟩
  have hGunion : (⋃ k,C (r k)) = G := by
    apply Subset.antisymm
    · exact iUnion_subset (fun k => connectedComponentIn_mono a inter_subset_left)
    · intro w hw
      have hev := f.forwardComponent_target_radial_cuts_exhaust_compacts hz n hΩ ha
        isCompact_singleton (singleton_subset_iff.mpr hw)
      obtain ⟨k,hk⟩ := (hr.eventually hev).exists
      exact mem_iUnion.mpr ⟨k,hk (mem_singleton w)⟩
  change (∫⁻ w in G,ENNReal.ofReal (δ w ^ 2)) = _
  calc
    _ = (∫⁻ w in ⋃ k,C (r k),ENNReal.ofReal (δ w ^ 2)) :=
      congrArg (fun A : Set ℂ => ∫⁻ w in A,ENNReal.ofReal (δ w ^ 2)) hGunion.symm
    _ = ⨆ k,∫⁻ w in C (r k),ENNReal.ofReal (δ w ^ 2) :=
      setLIntegral_iUnion_of_directed _ hdir
    _ = _ := by
      congr 1
      funext k
      have hi := (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a (r k)).2.2.mono_set
        (subset_closure : C (r k) ⊆ closure (C (r k)))
      exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun w => sq_nonneg (δ w)))).symm

/-- Infinite marked-preimage area gives divergence of the SAME finite real
radial areas along the original cofinal sequence. The infinite-area input
is explicit; this theorem does not assert the missing cluster-value result. -/
theorem forwardComponent_cofinal_radial_area_tendsto_atTop
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (harea : (∫⁻ w in connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) a,
      ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w)^2)) = ∞) :
    Tendsto (fun k => ∫ w in connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) (r k)) a,
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) w)^2)
      atTop atTop := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let I := fun R => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) R) a,
    (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) w)^2
  have hI : Monotone I := (f.forwardComponent_compact_target_radial_area_monotone hn hz n Ω hΩk hΩV a).2
  have hsup : (⨆ k,ENNReal.ofReal (I (r k))) = ∞ :=
    (f.forwardComponent_cofinal_radial_area_iSup hn hz n hΩ hΩk hΩV ha hr).symm.trans harea
  apply Filter.tendsto_atTop.mpr
  intro B
  have hex : ∃ k,B < I (r k) := by
    by_contra h
    push Not at h
    have hh : (⨆ k,ENNReal.ofReal (I (r k))) ≤ ENNReal.ofReal B :=
      iSup_le (fun k => ENNReal.ofReal_le_ofReal (h k))
    rw [hsup] at hh
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
  obtain ⟨k,hk⟩ := hex
  filter_upwards [hr.eventually (eventually_ge_atTop (r k))] with j hj
  exact hk.le.trans (hI hj)
end WanderingDynamics.PlaneMeromorphicMap
