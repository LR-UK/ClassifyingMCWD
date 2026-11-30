module
public import BoundedWanderingDomains.Surfaces.SurfaceSchwarz
public import RiemannDynamics.Hyperbolic.DiskModel.DiskMetric
public import RiemannDynamics.Hyperbolic.DiskModel.SchwarzPick

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Hyperbolic distance as the infimum of disc distances between lifts.
This uses an actual holomorphic disc covering, not an arbitrary distance field.
Metric properties and cover-independence are proved in CoverMetric and
GeometryCompatibility; CoverProperness proves completeness. -/
def coverDistance (p : DiscCover M) (x y : M) : ℝ :=
  sInf {r : ℝ | ∃ u v : unitDisc,
    p.projection u = x ∧ p.projection v = y ∧
      r = RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ)}

/-- The coordinate expression (2.2) for hyperbolic distortion, evaluated
in the atlas charts at x and f(x). Densities reuse BoundedWanderingDomains.
SurfaceDistortionLimit proves agreement with the original distance-limit
definition; GeometryCompatibility proves independence of the chosen covers. -/
def hyperbolicDistortion (p : DiscCover M) (q : DiscCover N)
    (f : M → N) (x : M) : ℝ :=
  q.density (chartAt ℂ (f x)) (f x) *
      ‖deriv ((chartAt ℂ (f x)) ∘ f ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)‖ /
    p.density (chartAt ℂ x) x

theorem hyperbolicDistortion_nonneg (p : DiscCover M) (q : DiscCover N)
    (f : M → N) (x : M) : 0 ≤ hyperbolicDistortion p q f x := by
  have hp := p.density_pos (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
    (mem_chart_source ℂ x)
  have hq := q.density_pos (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
    (mem_chart_source ℂ (f x))
  exact div_nonneg (mul_nonneg hq.le (norm_nonneg _)) hp.le

/-- The inequality part of Theorem 2.3 in the manuscript's coordinate
expression. This does not yet prove the covering-map equality case. -/
theorem hyperbolicDistortion_le_one (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M) :
    hyperbolicDistortion p q f x ≤ 1 := by
  have hp := p.density_pos (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
    (mem_chart_source ℂ x)
  apply (div_le_one hp).2
  exact p.density_schwarz q hf
    (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
    (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
    (mem_chart_source ℂ x) (mem_chart_source ℂ (f x))

theorem coverDistance_nonneg (p : DiscCover M) (x y : M) :
    0 ≤ coverDistance p x y := by
  obtain ⟨u, hu⟩ := p.surjective x
  obtain ⟨v, hv⟩ := p.surjective y
  unfold coverDistance
  apply le_csInf (s := {r : ℝ | ∃ a b : unitDisc, p.projection a = x ∧ p.projection b = y ∧ r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}) ⟨_, u, v, hu, hv, rfl⟩
  rintro r ⟨a, b, _, _, rfl⟩
  exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _

theorem coverDistance_le (p : DiscCover M) (u v : unitDisc) :
    coverDistance p (p.projection u) (p.projection v) ≤
      RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := by
  unfold coverDistance
  apply csInf_le (s := {r : ℝ | ∃ a b : unitDisc, p.projection a = p.projection u ∧ p.projection b = p.projection v ∧ r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}) ?_ ⟨u, v, rfl, rfl, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨a, b, _, _, rfl⟩
  exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _

@[simp] theorem coverDistance_self (p : DiscCover M) (x : M) :
    coverDistance p x x = 0 := by
  obtain ⟨u, rfl⟩ := p.surjective x
  exact le_antisymm (by simpa only [RiemannDynamics.hyperbolicDistDisk_self]
    using coverDistance_le p u u) (coverDistance_nonneg p _ _)

theorem disc_distance_nonexpansive {h : unitDisc → unitDisc}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (u v : unitDisc) :
    RiemannDynamics.hyperbolicDistDisk (h u : ℂ) (h v : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := by
  have hd := planeExtension_differentiableOn
    ((mdifferentiable_subtype_val unitDisc).comp hh)
  have hm : MapsTo (planeExtension (fun z => (h z : ℂ))) (ball 0 1) (ball 0 1) := by
    intro z hz
    change planeExtension (fun z => (h z : ℂ)) (⟨z, hz⟩ : unitDisc) ∈ ball 0 1
    rw [planeExtension_coe]
    exact (h ⟨z, hz⟩).2
  simpa only [planeExtension_coe, Function.comp_apply] using RiemannDynamics.schwarzPick hd hm u.2 v.2

/-- Distance form of Schwarz–Pick, obtained by the standard covering lift.
This is the distance inequality used in the paper at line 587. -/
theorem coverDistance_nonexpansive (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x y : M) :
    coverDistance q (f x) (f y) ≤ coverDistance p x y := by
  obtain ⟨u₀, hu₀⟩ := p.surjective x
  obtain ⟨v₀, hv₀⟩ := p.surjective y
  unfold coverDistance
  apply le_csInf (s := {r : ℝ | ∃ a b : unitDisc, p.projection a = x ∧ p.projection b = y ∧ r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}) ⟨_, u₀, v₀, hu₀, hv₀, rfl⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨w, hw⟩ := q.surjective (f (p.projection u))
  obtain ⟨h, _, hfac, hh⟩ := exists_holomorphic_lift q.holomorphic q.covering
    (hf.comp p.holomorphic) u w hw
  have he_u : q.projection (h u) = f x := by simpa only [Function.comp_apply, hu] using congrFun hfac u
  have he_v : q.projection (h v) = f y := by simpa only [Function.comp_apply, hv] using congrFun hfac v
  calc
    coverDistance q (f x) (f y) = coverDistance q (q.projection (h u)) (q.projection (h v)) := by
      rw [he_u, he_v]
    _ ≤ RiemannDynamics.hyperbolicDistDisk (h u : ℂ) (h v : ℂ) := coverDistance_le q _ _
    _ ≤ RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := disc_distance_nonexpansive hh u v

end MCWDClassification
