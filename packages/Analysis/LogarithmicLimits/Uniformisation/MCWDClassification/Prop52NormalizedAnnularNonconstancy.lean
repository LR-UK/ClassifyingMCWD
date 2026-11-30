module
public import MCWDClassification.Prop52ExpandingAnnulusOmittedLimits
public import MCWDClassification.Prop52PuncturedFiniteChartConvergence
public import MCWDClassification.Prop52AnnularConstantExclusion

/-! The actual marked-circle separation excludes constant spherical limits
of normalized annular embeddings. -/
@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- A normalized annular limit whose marked compact image continues to
separate zero cannot be constant. The marked set may be the unit circle. -/
theorem nonconstant_limit_of_normalization_filledHull_separation
    {f : ℕ → ℂ → ℂ} (g : C(({0}ᶜ : Set ℂ), ℂ̂))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : ℂ̂)) g atTop)
    (z₀ : ({0}ᶜ : Set ℂ)) (hnorm : ∀ n, f n z₀ = 1)
    {K : Set ({0}ᶜ : Set ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsep : ∀ᶠ n in atTop,
      (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f n z) '' K)) :
    ∀ p : ℂ̂, ¬ ∀ z, g z = p := by
  intro p hp
  have hg₀ : g z₀ = ((1 : ℂ) : ℂ̂) := by
    apply tendsto_nhds_unique (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z₀))
    simpa only [hnorm] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ((1 : ℂ) : ℂ̂)) atTop (𝓝 ((1 : ℂ) : ℂ̂)))
  have hp₁ : p = ((1 : ℂ) : ℂ̂) := (hp z₀).symm.trans hg₀
  have hg₁ : ∀ z, g z = ((1 : ℂ) : ℂ̂) := fun z => (hp z).trans hp₁
  have hfinite : ∀ z, g z ≠ ∞ := fun z => by rw [hg₁]; exact OnePoint.coe_ne_infty _
  have hchart := finiteChart_locallyUniform_on_punctured_plane
    (F := fun n z => ((f n z : ℂ) : ℂ̂)) g hconv hfinite
  have hcc : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun _ => (1 : ℂ)) atTop := by
    simpa only [hg₁, chartFiniteMap] using hchart
  have hu : TendstoUniformlyOn (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun _ => (1 : ℂ)) atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      hcc.tendstoLocallyUniformlyOn
  have h10 := constant_eq_zero_of_uniform_limit_filledHull_separation hKne hu hsep
  exact one_ne_zero h10

end MCWDClassification

