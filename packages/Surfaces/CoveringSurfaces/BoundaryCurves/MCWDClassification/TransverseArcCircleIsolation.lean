module
public import MCWDClassification.AnalyticArcCountableCharts
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.DiscreteSubset

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- Mathlib's nonzero-derivative punctured-neighbourhood theorem isolates
the ACTUAL level fibre. Strict differentiability/local injectivity is not
assumed. -/
theorem nonzero_derivative_level_fibre_locally_singleton
    {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t)
    (hd : deriv ψ t ≠ 0) :
    ∀ᶠ s in 𝓝 t, ψ s = ψ t → s = t := by
  have hne : ∀ᶠ s in 𝓝[≠] t, ψ s ≠ ψ t := hψ.hasDerivAt.eventually_ne hd
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with s hs hlevel
  by_contra hst
  exact hs hst hlevel

/-- Radial transversality in an actual analytic-arc coordinate isolates
its intersection with the circle through the marked point. The chart's
homeomorphism properties suffice for the transfer from its real parameter. -/
theorem radial_transverse_arc_chart_locally_isolated
    {S : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ)
    (hp : p ∈ e.source)
    (haxis : ∀ q ∈ e.source, q ∈ S ↔ (e q).re = 0)
    (ht : (t : ℂ) * Complex.I ∈ e.target)
    (hpt : e.symm ((t : ℂ) * Complex.I) = p)
    (hψ : DifferentiableAt ℝ
      (fun s : ℝ => dist (e.symm ((s : ℂ) * Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ) * Complex.I)) (0 : ℂ)) t ≠ 0) :
    ∀ᶠ q in 𝓝 p, q ∈ S ∩ sphere (0 : ℂ) ‖p‖ → q = p := by
  let ψ := fun s : ℝ => dist (e.symm ((s : ℂ) * Complex.I)) (0 : ℂ)
  let θ := fun q : ℂ => (e q).im
  have hept : e p = (t : ℂ) * Complex.I := by
    rw [← hpt]
    exact e.right_inv ht
  have hθp : θ p = t := by
    dsimp [θ]
    rw [hept]
    simp
  have hθc : ContinuousAt θ p :=
    Complex.continuous_im.continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hp))
  have hθt : Tendsto θ (𝓝 p) (𝓝 t) := by
    rw [← hθp]
    exact hθc
  have hnear : ∀ᶠ q in 𝓝 p, ψ (θ q) = ψ t → θ q = t :=
    hθt.eventually (nonzero_derivative_level_fibre_locally_singleton hψ hd)
  filter_upwards [hnear, e.open_source.mem_nhds hp] with q hq hqs hqS
  have heq : e q = (θ q : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [θ, (haxis q hqs).mp hqS.1]
  have hback : e.symm ((θ q : ℂ) * Complex.I) = q := by
    rw [← heq]
    exact e.left_inv hqs
  have hlevel : ψ (θ q) = ψ t := by
    dsimp [ψ]
    rw [hback, hpt]
    simpa only [mem_sphere, dist_zero_right] using hqS.2
  have hθqt : θ q = t := hq hlevel
  apply e.injOn hqs hp
  rw [heq, hθqt, hept]

/-- A compact set of transverse intersections is finite. Local isolation
is derived from the supplied actual chart/parameter data, and Mathlib's
compact-discrete theorem supplies finiteness. -/
theorem compact_finite_of_radial_transverse_charts
    {K S : Set ℂ} (hK : IsCompact K) (r : ℝ) (hKr : K ⊆ sphere (0 : ℂ) r)
    (hcharts : ∀ p ∈ K, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
      p ∈ e.source ∧ (∀ q ∈ e.source, q ∈ S ↔ (e q).re = 0) ∧
      (t : ℂ) * Complex.I ∈ e.target ∧ e.symm ((t : ℂ) * Complex.I) = p ∧
      DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ) * Complex.I)) (0 : ℂ)) t ∧
      deriv (fun s : ℝ => dist (e.symm ((s : ℂ) * Complex.I)) (0 : ℂ)) t ≠ 0) :
    K.Finite := by
  have hKS : K ⊆ S := by
    intro p hpK
    obtain ⟨e, t, hp, haxis, ht, hpt, _, _⟩ := hcharts p hpK
    apply (haxis p hp).mpr
    rw [← hpt, e.right_inv ht]
    simp
  apply hK.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hpK
  obtain ⟨e, t, hp, haxis, ht, hpt, hψ, hd⟩ := hcharts p hpK
  have hpr : ‖p‖ = r := by simpa only [mem_sphere, dist_zero_right] using hKr hpK
  have hiso := radial_transverse_arc_chart_locally_isolated e t hp haxis ht hpt hψ hd
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ K → q = p := by
    filter_upwards [hiso] with q hq hqK
    apply hq
    exact ⟨hKS hqK, hpr.symm ▸ hKr hqK⟩
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.mp hnear
  refine ⟨V, hVo, ?_⟩
  ext q
  constructor
  · rintro ⟨hqV, hqK⟩
    exact mem_singleton_iff.mpr (hV hqV hqK)
  · intro hqp
    obtain rfl := mem_singleton_iff.mp hqp
    exact ⟨hpV, hpK⟩

end MCWDClassification
