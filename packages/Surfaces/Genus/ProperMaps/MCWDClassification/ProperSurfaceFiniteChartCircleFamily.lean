module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.ProperSurfaceFiniteCircleRadiusSelection
public import MCWDClassification.SurfaceChartCircleIntersections

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual round circle in a complex surface chart. This is proof
construction data, not an additional manuscript foliation predicate. -/
def surfaceChartCircle {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (a : N) (r : ℝ) : Set N :=
  (chartAt ℂ a).symm '' sphere (chartAt ℂ a a) r

/-- The squared radius in the second chart is a regular value along the
first chart circle, using the standard compact parameter interval. -/
def surfaceChartCircleRegularValue {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    (a : N) (r : ℝ) (b : N) (s : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (2 * Real.pi),
    (chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r t) ∈ surfaceChartCircle b s →
    deriv (fun θ : ℝ => Complex.normSq ((chartAt ℂ b)
      ((chartAt ℂ a).symm (circleMap (chartAt ℂ a a) r θ)) - chartAt ℂ b b)) t ≠ 0

/-- Finite chart-disc selection data. Radii stay in prescribed intervals,
boundaries avoid branch values, distinct circles meet regularly, and no
point lies on three selected circles. All conditions are construction
conclusions; no bordered structure or genus conclusion is an input. -/
structure SurfaceChartCircleSelection
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (center : ι → N) (lower upper : ι → ℝ) (s : Finset ι) where
  radius : ι → ℝ
  bounds : ∀ i ∈ s, radius i ∈ Ioo (lower i) (upper i)
  unramified : ∀ i ∈ s, ∀ x, f x ∈ surfaceChartCircle (center i) (radius i) →
    deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0
  regularPair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    surfaceChartCircleRegularValue (center i) (radius i) (center j) (radius j) ∨
    surfaceChartCircleRegularValue (center j) (radius j) (center i) (radius i)
  noTriple : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → j ≠ k → i ≠ k →
    Disjoint (surfaceChartCircle (center i) (radius i) ∩
      surfaceChartCircle (center j) (radius j)) (surfaceChartCircle (center k) (radius k))

/-- The selected circles have finite pairwise intersections. -/
theorem SurfaceChartCircleSelection.finite_pair_intersection
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    {f : M → N} {center : ι → N} {lower upper : ι → ℝ} {s : Finset ι}
    (S : SurfaceChartCircleSelection f center lower upper s)
    (hlo : ∀ i, 0 ≤ lower i)
    (ht : ∀ i, closedBall (chartAt ℂ (center i) (center i)) (upper i) ⊆
      (chartAt ℂ (center i)).target)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    (surfaceChartCircle (center i) (S.radius i) ∩
      surfaceChartCircle (center j) (S.radius j)).Finite := by
  have hpos (k : ι) (hk : k ∈ s) : 0 ≤ S.radius k := (hlo k).trans (S.bounds k hk).1.le
  have htarget (k : ι) (hk : k ∈ s) :
      closedBall (chartAt ℂ (center k) (center k)) (S.radius k) ⊆
        (chartAt ℂ (center k)).target :=
    (closedBall_subset_closedBall (S.bounds k hk).2.le).trans (ht k)
  rcases S.regularPair i hi j hj hne with h | h
  · exact finite_surface_chart_circle_intersection_of_regular_radius (center i) (center j)
      (S.radius i) (S.radius j) (hpos i hi) (htarget i hi) (htarget j hj) h
  · simpa only [surfaceChartCircle, inter_comm] using
      finite_surface_chart_circle_intersection_of_regular_radius (center j) (center i)
        (S.radius j) (S.radius i) (hpos j hj) (htarget j hj) (htarget i hi) h

/-- A finite family of chart discs can be chosen simultaneously in the
required radius intervals, with branch-value-free boundaries, regular
pairwise crossings and no triple intersection. -/
theorem exists_surfaceChartCircleSelection
    {M N ι : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (center : ι → N) (lower upper : ι → ℝ)
    (hlo : ∀ i, 0 ≤ lower i) (hlu : ∀ i, lower i < upper i)
    (ht : ∀ i, closedBall (chartAt ℂ (center i) (center i)) (upper i) ⊆
      (chartAt ℂ (center i)).target) (s : Finset ι) :
    Nonempty (SurfaceChartCircleSelection f center lower upper s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{
      radius := lower
      bounds := by simp
      unramified := by simp
      regularPair := by simp
      noTriple := by simp }⟩
  | @insert j s hjs ih =>
    obtain ⟨old⟩ := ih
    let bad : Set N := ⋃ i : s, ⋃ k : s, if i.val = k.val then ∅ else
      surfaceChartCircle (center i) (old.radius i) ∩ surfaceChartCircle (center k) (old.radius k)
    have hbad : bad.Finite := by
      apply Set.finite_iUnion
      intro i
      apply Set.finite_iUnion
      intro k
      split_ifs with hik
      · exact finite_empty
      · exact old.finite_pair_intersection hlo ht i.property k.property hik
    have holdpos (i : s) : 0 ≤ old.radius i := (hlo i).trans (old.bounds i i.property).1.le
    have holdt (i : s) : closedBall (chartAt ℂ (center i) (center i)) (old.radius i) ⊆
        (chartAt ℂ (center i)).target :=
      (closedBall_subset_closedBall (old.bounds i i.property).2.le).trans (ht i)
    obtain ⟨r, hr, havoid, hbranch, hcross⟩ :=
      exists_surface_chart_radius_regular_for_finite_circles f hf ho hp (center j)
        (lower j) (upper j) (hlo j) (hlu j) (ht j)
        (fun i : s => center i) (fun i : s => old.radius i) holdpos holdt bad hbad
    let ρ := Function.update old.radius j r
    have hnew : ρ j = r := by simp [ρ]
    have hold (i : ι) (hi : i ∈ s) : ρ i = old.radius i := by
      have hij : i ≠ j := by intro h; exact hjs (h ▸ hi)
      simp [ρ, hij]
    have avoid (i k : s) (hik : i.val ≠ k.val) (z : N)
        (hzi : z ∈ surfaceChartCircle (center i) (old.radius i))
        (hzk : z ∈ surfaceChartCircle (center k) (old.radius k))
        (hzj : z ∈ surfaceChartCircle (center j) r) : False := by
      apply disjoint_left.mp havoid hzj
      apply mem_iUnion.mpr
      refine ⟨i, mem_iUnion.mpr ⟨k, ?_⟩⟩
      simpa only [ite_eq_right hik, mem_inter_iff] using And.intro hzi hzk
    refine ⟨{ radius := ρ, bounds := ?_, unramified := ?_, regularPair := ?_, noTriple := ?_ }⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | hi
      · subst i
        simpa only [hnew] using hr
      · simpa only [hold i hi] using old.bounds i hi
    · intro i hi x hx
      rcases Finset.mem_insert.mp hi with h | hi
      · subst i
        rw [hnew] at hx
        exact hbranch x hx
      · rw [hold i hi] at hx
        exact old.unramified i hi x hx
    · intro i hi k hk hik
      by_cases hij : i = j
      · subst i
        have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hik.symm
        apply Or.inr
        rw [hold k hks, hnew]
        exact hcross ⟨k, hks⟩
      by_cases hkj : k = j
      · subst k
        have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
        apply Or.inl
        rw [hold i his, hnew]
        exact hcross ⟨i, his⟩
      have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hij
      have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hkj
      rw [hold i his, hold k hks]
      exact old.regularPair i his k hks hik
    · intro i hi k hk l hl hik hkl hil
      apply disjoint_left.mpr
      rintro z ⟨hzi, hzk⟩ hzl
      by_cases hij : i = j
      · subst i
        have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hik.symm
        have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left hil.symm
        rw [hnew] at hzi
        rw [hold k hks] at hzk
        rw [hold l hls] at hzl
        exact avoid ⟨k, hks⟩ ⟨l, hls⟩ hkl z hzk hzl hzi
      by_cases hkj : k = j
      · subst k
        have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hij
        have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left hkl.symm
        rw [hold i his] at hzi
        rw [hnew] at hzk
        rw [hold l hls] at hzl
        exact avoid ⟨i, his⟩ ⟨l, hls⟩ hil z hzi hzl hzk
      by_cases hlj : l = j
      · subst l
        have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hij
        have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hkj
        rw [hold i his] at hzi
        rw [hold k hks] at hzk
        rw [hnew] at hzl
        exact avoid ⟨i, his⟩ ⟨k, hks⟩ hik z hzi hzk hzl
      have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hij
      have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hkj
      have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left hlj
      rw [hold i his] at hzi
      rw [hold k hks] at hzk
      rw [hold l hls] at hzl
      exact disjoint_left.mp (old.noTriple i his k hks l hls hik hkl hil) ⟨hzi, hzk⟩ hzl

#print axioms SurfaceChartCircleSelection.finite_pair_intersection
#print axioms exists_surfaceChartCircleSelection
end MCWDClassification
