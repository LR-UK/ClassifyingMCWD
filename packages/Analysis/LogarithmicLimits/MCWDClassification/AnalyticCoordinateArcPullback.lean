module
public import MCWDClassification.AnnularRegularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Pulling an analytic real-parameter curve back through a regular
holomorphic coordinate preserves analyticity, including one-sided interval
endpoints. This is the inverse-coordinate arc step at original lines 913--915. -/
theorem analyticWithinAt_of_regular_holomorphic_coordinate
    (q : ℂ → ℂ) (α : ℝ → ℂ) (S : Set ℝ) (t : ℝ)
    (hq : AnalyticAt ℂ q (α t)) (hd : deriv q (α t) ≠ 0)
    (hα : ContinuousWithinAt α S t)
    (hcomp : AnalyticWithinAt ℝ (q ∘ α) S t) :
    AnalyticWithinAt ℝ α S t := by
  let r := hq.hasStrictDerivAt.localInverse q (deriv q (α t)) (α t) hd
  have hr : AnalyticAt ℂ r (q (α t)) := hq.analyticAt_localInverse hd
  have hleft : ∀ᶠ y in 𝓝 (α t), r (q y) = y :=
    HasStrictDerivAt.eventually_left_inverse hq.hasStrictDerivAt hd
  have hzero : r (q (α t)) = α t := hleft.self_of_nhds
  have hback : AnalyticWithinAt ℝ (r ∘ (q ∘ α)) S t :=
    (hr.restrictScalars (𝕜 := ℝ)).comp_analyticWithinAt (f := q ∘ α) hcomp
  have heq : (fun s => r (q (α s))) =ᶠ[𝓝[S] t] α := hα.eventually hleft
  exact hback.congr_of_eventuallyEq heq.symm hzero.symm

/-- The same inverse-coordinate argument simultaneously on a parameter
set. In particular it applies to the closed interval used for joining arcs. -/
theorem analyticOn_of_regular_holomorphic_coordinate
    (q : ℂ → ℂ) (α : ℝ → ℂ) (S : Set ℝ)
    (hq : ∀ t ∈ S, AnalyticAt ℂ q (α t))
    (hd : ∀ t ∈ S, deriv q (α t) ≠ 0)
    (hα : ContinuousOn α S) (hcomp : AnalyticOn ℝ (q ∘ α) S) :
    AnalyticOn ℝ α S := by
  intro t ht
  exact analyticWithinAt_of_regular_holomorphic_coordinate q α S t
    (hq t ht) (hd t ht) (hα t ht) (hcomp t ht)

/-- An arc whose regular holomorphic coordinate is the straight joining
segment is real analytic on its parameter set. -/
theorem analyticOn_of_coordinate_lineMap
    (q : ℂ → ℂ) (α : ℝ → ℂ) (S : Set ℝ) (A B : ℂ)
    (hq : ∀ t ∈ S, AnalyticAt ℂ q (α t))
    (hd : ∀ t ∈ S, deriv q (α t) ≠ 0)
    (hα : ContinuousOn α S)
    (hline : ∀ t ∈ S, q (α t) = AffineMap.lineMap A B t) :
    AnalyticOn ℝ α S := by
  apply analyticOn_of_regular_holomorphic_coordinate q α S hq hd hα
  intro t ht
  have ha : AnalyticAt ℝ (fun s : ℝ => (1 - s) • A + s • B) t :=
    ((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add
      (analyticAt_id.smul analyticAt_const)
  have hb : AnalyticAt ℝ (fun s : ℝ => AffineMap.lineMap A B s) t := by
    simpa only [AffineMap.lineMap_apply_module] using ha
  exact hb.analyticWithinAt.congr hline (hline t ht)
end MCWDClassification


