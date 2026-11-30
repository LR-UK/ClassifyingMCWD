module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.SurfaceChartCircleCriticalRadii

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Choose an actual chart radius simultaneously avoiding branch values,
a finite set of surface points, and all critical squared-radius values
along a given finite family of chart circles. The last clause is the
analytic non-tangency condition; a compact bordered structure is not
assumed in this selection statement. -/
theorem exists_surface_chart_radius_regular_for_finite_circles
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (y : N) (L R : ℝ) (hL : 0 ≤ L) (hLR : L < R)
    (hR : closedBall (chartAt ℂ y y) R ⊆ (chartAt ℂ y).target)
    {ι : Type*} [Fintype ι] (a : ι → N) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (ht : ∀ i, closedBall (chartAt ℂ (a i) (a i)) (r i) ⊆ (chartAt ℂ (a i)).target)
    (bad : Set N) (hbad : bad.Finite) :
    let p := fun (i : ι) (t : ℝ) =>
      (chartAt ℂ (a i)).symm (circleMap (chartAt ℂ (a i) (a i)) (r i) t)
    let v := fun (i : ι) (t : ℝ) => Complex.normSq ((chartAt ℂ y) (p i t) - chartAt ℂ y y)
    ∃ s ∈ Ioo L R,
      Disjoint ((chartAt ℂ y).symm '' sphere (chartAt ℂ y y) s) bad ∧
      (∀ x, f x ∈ (chartAt ℂ y).symm '' sphere (chartAt ℂ y y) s →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) ∧
      ∀ i t, t ∈ Icc 0 (2 * Real.pi) →
        p i t ∈ (chartAt ℂ y).symm '' sphere (chartAt ℂ y y) s →
        deriv (v i) t ≠ 0 := by
  classical
  let c := chartAt ℂ y
  let D := c.symm '' closedBall (c y) R
  let p := fun (i : ι) (t : ℝ) =>
    (chartAt ℂ (a i)).symm (circleMap (chartAt ℂ (a i) (a i)) (r i) t)
  let v := fun (i : ι) (t : ℝ) => Complex.normSq (c (p i t) - c y)
  let Q := fun i => Icc 0 (2 * Real.pi) ∩ (p i) ⁻¹' D
  let C := fun i => v i '' {t ∈ Q i | deriv (v i) t = 0}
  have hC (i : ι) : (C i).Finite :=
    finite_surface_chart_circle_critical_radii (a i) y (r i) R (hr i) (ht i) hR 0 (2 * Real.pi)
  have hD : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono hR)
  let B := D ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  have hB : B.Finite := finite_surface_critical_values_over_compact_of_proper f hf ho hp D hD
  let rad := fun z : N => dist (c z) (c y)
  let S := (rad '' B ∪ rad '' bad) ∪ ⋃ i, Real.sqrt '' C i
  have hS : S.Finite :=
    ((hB.image rad).union (hbad.image rad)).union
      (Set.finite_iUnion (fun i => (hC i).image Real.sqrt))
  obtain ⟨s, hs, hsnot⟩ := (Ioo_infinite hLR).exists_notMem_finite hS
  have hspos : 0 < s := lt_of_le_of_lt hL hs.1
  have hsR : closedBall (c y) s ⊆ closedBall (c y) R := closedBall_subset_closedBall hs.2.le
  have radius_eq (z : N) (hz : z ∈ c.symm '' sphere (c y) s) : rad z = s := by
    obtain ⟨w, hw, hwe⟩ := hz
    change dist (c z) (c y) = s
    rw [← hwe, c.right_inv (hR (hsR (sphere_subset_closedBall hw)))]
    exact mem_sphere.mp hw
  have subset_D : c.symm '' sphere (c y) s ⊆ D := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hsR (sphere_subset_closedBall hw), rfl⟩
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro z hz hzb
    apply hsnot
    exact Or.inl (Or.inr ⟨z, hzb, radius_eq z hz⟩)
  · intro x hx hzero
    apply hsnot
    exact Or.inl (Or.inl ⟨f x, ⟨subset_D hx, x, hzero, rfl⟩, radius_eq (f x) hx⟩)
  · intro i t htI hpt hzero
    have hptD : p i t ∈ D := subset_D hpt
    have hv : v i t = s ^ 2 := by
      have hd := radius_eq (p i t) hpt
      change dist (c (p i t)) (c y) = s at hd
      change Complex.normSq (c (p i t) - c y) = s ^ 2
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hd]
    apply hsnot
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨i, v i t, ⟨t, ⟨⟨htI, hptD⟩, hzero⟩, rfl⟩, ?_⟩
    rw [hv, Real.sqrt_sq hspos.le]

#print axioms exists_surface_chart_radius_regular_for_finite_circles
end MCWDClassification
