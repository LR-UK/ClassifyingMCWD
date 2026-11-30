module
public import MCWDClassification.Prop52NormalizedRadialEmbedding

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Exact inner radius after normalizing the actual radial model at its
base point. It is measured by the distance in SAME harmonic height to the
upper endpoint, not by an unrelated comparable radius. -/
theorem prop52_normalized_model_inner_radius
    {M : Type*} [TopologicalSpace M] (B : TopologicalSpace.Opens M)
    (u : M → ℝ) (e : OpenPartialHomeomorph B ℂ) (a : B) (l r t : ℝ)
    (hNorm : ‖e a‖ = Real.exp (-(2 * Real.pi / t) * (u a - l))) :
    Real.exp (-(2 * Real.pi / t) * (r - l)) / ‖e a‖ =
      Real.exp (-(2 * Real.pi / t) * (r - u a)) := by
  rw [hNorm, ← Real.exp_sub]
  congr 1
  ring

/-- Exact outer radius after the same actual normalization. -/
theorem prop52_normalized_model_outer_radius
    {M : Type*} [TopologicalSpace M] (B : TopologicalSpace.Opens M)
    (u : M → ℝ) (e : OpenPartialHomeomorph B ℂ) (a : B) (l t : ℝ)
    (hNorm : ‖e a‖ = Real.exp (-(2 * Real.pi / t) * (u a - l))) :
    1 / ‖e a‖ = Real.exp ((2 * Real.pi / t) * (u a - l)) := by
  rw [hNorm, one_div, ← Real.exp_neg]
  congr 1
  ring

/-- The actual base point stays strictly between the retained height
endpoints, so the normalized radial model annuli exhaust the punctured plane
as their positive periods shrink. This is the classical normal-family source. -/
theorem prop52_normalized_model_radii_expand
    (q t : ℕ → ℝ) (l r q₀ : ℝ) (hl : l < q₀) (hr : q₀ < r)
    (hq : Tendsto q atTop (𝓝 q₀)) (ht : Tendsto t atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < t n) :
    Tendsto (fun n => Real.exp (-(2 * Real.pi / t n) * (r - q n))) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.exp ((2 * Real.pi / t n) * (q n - l))) atTop atTop := by
  have htGT : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨ht, hpos⟩
  have hcoef : Tendsto (fun n => 2 * Real.pi / t n) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp htGT).const_mul_atTop Real.two_pi_pos
  have hlo : Tendsto (fun n => (q n - l) * (2 * Real.pi / t n)) atTop atTop :=
    (hq.sub_const l).pos_mul_atTop (sub_pos.mpr hl) hcoef
  have hhi : Tendsto (fun n => (r - q n) * (2 * Real.pi / t n)) atTop atTop :=
    (tendsto_const_nhds.sub hq).pos_mul_atTop (sub_pos.mpr hr) hcoef
  constructor
  · have hn := tendsto_neg_atTop_atBot.comp hhi
    have he := Real.tendsto_exp_atBot.comp hn
    convert he using 1
    funext n
    dsimp only [Function.comp_def]
    congr 1
    ring
  · have he := Real.tendsto_exp_atTop.comp hlo
    convert he using 1
    funext n
    dsimp only [Function.comp_def]
    congr 1
    ring
end MCWDClassification

