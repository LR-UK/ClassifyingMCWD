module
public import TauCeti.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification
set_option backward.isDefEq.respectTransparency false

/-- The local power form of a nonconstant holomorphic germ. The analytic
root is taken from TauCeti; its nonzero derivative provides the local
coordinate needed for lifting through a critical point. -/
theorem exists_holomorphic_local_power
    (f : ℂ → ℂ) (z₀ : ℂ) (hf : AnalyticAt ℂ f z₀)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 z₀] (fun _ => c)) :
    ∃ (n : ℕ) (q : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ q z₀ ∧
      q z₀ = 0 ∧ deriv q z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, f z = f z₀ + (q z) ^ n := by
  let A : ℂ → ℂ := fun z => f z - f z₀
  have hA : AnalyticAt ℂ A z₀ := hf.sub analyticAt_const
  have htop : analyticOrderAt A z₀ ≠ ⊤ := by
    intro h
    apply hnc
    refine ⟨f z₀, ?_⟩
    filter_upwards [analyticOrderAt_eq_top.mp h] with z hz
    exact sub_eq_zero.mp hz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  have hn0 : n ≠ 0 := by
    intro hz
    have hzero : analyticOrderAt A z₀ = 0 := by simpa [hz] using hn.symm
    have hbad := hA.analyticOrderAt_eq_zero.mp hzero
    exact hbad (sub_self _)
  obtain ⟨g, hg, hg0, hfactor⟩ := hA.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨h, hh, hroot⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hg hn0).mpr
    (by rw [hg.analyticOrderAt_eq_zero.mpr hg0]; exact dvd_zero _)
  have hh0 : h z₀ ≠ 0 := by
    intro hz
    have he : g z₀ = h z₀ ^ n := Filter.EventuallyEq.eq_of_nhds hroot
    rw [hz, zero_pow hn0] at he
    exact hg0 he
  let q : ℂ → ℂ := fun z => (z - z₀) * h z
  have hq : AnalyticAt ℂ q z₀ := (analyticAt_id.sub analyticAt_const).mul hh
  have hd : HasDerivAt q (h z₀) z₀ := by
    convert! ((hasDerivAt_id z₀).sub_const z₀).mul hh.differentiableAt.hasDerivAt using 1
    simp
  refine ⟨n, q, Nat.pos_of_ne_zero hn0, hq, by simp [q], hd.deriv.symm ▸ hh0, ?_⟩
  filter_upwards [hfactor, hroot] with z hz hr
  change f z - f z₀ = (z - z₀) ^ n • g z at hz
  calc
    f z = f z₀ + (f z - f z₀) := by ring
    _ = f z₀ + (q z) ^ n := by rw [hz, smul_eq_mul, hr]; simp only [q, mul_pow]

/-- The power form on an actual open coordinate neighbourhood, including
critical points (where the positive exponent may exceed one). -/
theorem exists_local_power_coordinate
    (f : ℂ → ℂ) (z₀ : ℂ) (hf : AnalyticAt ℂ f z₀)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 z₀] (fun _ => c)) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ), 0 < n ∧ z₀ ∈ e.source ∧
      e z₀ = 0 ∧ ∀ z ∈ e.source, f z = f z₀ + (e z) ^ n := by
  obtain ⟨n, q, hn, hq, hq0, hd, hpow⟩ := exists_holomorphic_local_power f z₀ hf hnc
  have hs := hq.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hs.toOpenPartialHomeomorph q
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp hpow
  let E := e.restr U
  have hsource : E.source = e.source ∩ U := e.restr_source' U hUo
  refine ⟨n, E, hn, ?_, hq0, ?_⟩
  · rw [hsource]
    exact ⟨hs.mem_toOpenPartialHomeomorph_source, hzU⟩
  · intro z hz
    rw [hsource] at hz
    exact hU hz.2

end MCWDClassification
