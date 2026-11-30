module
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- An analytic real function has finitely many critical values on a small
interval around a specified point. Constant intervals are allowed: this
asserts finiteness of values, not finiteness of critical points. This is the
one-dimensional selection ingredient for transverse chart-circle boundaries. -/
theorem exists_ball_finite_real_analytic_critical_values
    {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ r : ℝ, 0 < r ∧ (f '' {t ∈ ball x r | deriv f t = 0}).Finite := by
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have hall := hz.and hf.eventually_analyticAt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
    have hdiff : DifferentiableOn ℝ f (ball x r) := by
      intro y hy
      exact ((hball hy).2.differentiableAt).differentiableWithinAt
    have hconst (y : ℝ) (hy : y ∈ ball x r) : f y = f x :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected hdiff
        (fun _ ht => (hball ht).1) hy (mem_ball_self hr)
    refine ⟨r, hr, (finite_singleton (f x)).subset ?_⟩
    rintro z ⟨t, ht, rfl⟩
    exact hconst t ht.1
  · have hloc : ∀ᶠ t in 𝓝 x, deriv f t = 0 → t = x := by
      rw [eventually_nhdsWithin_iff] at hn
      filter_upwards [hn] with t ht hzero
      by_contra htx
      exact ht htx hzero
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hloc
    refine ⟨r, hr, (finite_singleton (f x)).subset ?_⟩
    rintro z ⟨t, ht, rfl⟩
    rw [hball ht.1 ht.2]
    exact mem_singleton (f x)

/-- Finiteness of critical values of a real analytic function over an
actual compact subset, with analytic neighbourhoods at the subset points.
This is not the general smooth Sard theorem. -/
theorem finite_real_analytic_critical_values_on_compact
    (f : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K)
    (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    (f '' {x ∈ K | deriv f x = 0}).Finite := by
  classical
  choose r hr hfin using
    (fun x : K => exists_ball_finite_real_analytic_critical_values (hf x.val x.property))
  have hcover : K ⊆ ⋃ x : K, ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) hcover
  have hall : (⋃ x ∈ s, f '' {t ∈ ball x.val (r x) | deriv f t = 0}).Finite :=
    s.finite_toSet.biUnion (fun x _ => hfin x)
  apply hall.subset
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx.1)
  exact mem_iUnion₂.mpr ⟨a, has, x, ⟨hxa, hx.2⟩, rfl⟩

#print axioms exists_ball_finite_real_analytic_critical_values
#print axioms finite_real_analytic_critical_values_on_compact
end MCWDClassification
