module
public import MCWDClassification.HyperbolicGeometry
public import Mathlib.Tactic.Linarith

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- The quotient distance does not depend on the chosen holomorphic disc cover. -/
theorem coverDistance_independent (p q : DiscCover M) (x y : M) :
    coverDistance p x y = coverDistance q x y := by
  apply le_antisymm
  · simpa only [id_eq] using coverDistance_nonexpansive q p mdifferentiable_id x y
  · simpa only [id_eq] using coverDistance_nonexpansive p q mdifferentiable_id x y

theorem coverDistance_comm (p : DiscCover M) (x y : M) :
    coverDistance p x y = coverDistance p y x := by
  unfold coverDistance
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨v, u, hv, hu, RiemannDynamics.hyperbolicDistDisk_comm _ _⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨v, u, hv, hu, RiemannDynamics.hyperbolicDistDisk_comm _ _⟩

/-- The coordinate-density expression is independent of both chosen covers. -/
theorem hyperbolicDistortion_cover_independent (p p' : DiscCover M)
    (q q' : DiscCover N) (f : M → N) (x : M) :
    hyperbolicDistortion p q f x = hyperbolicDistortion p' q' f x := by
  unfold hyperbolicDistortion
  rw [p.density_independent p' (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
      (mem_chart_source ℂ x),
    q.density_independent q' (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
      (mem_chart_source ℂ (f x))]

/-- Align two intermediate lifts by holomorphic lifting. -/
theorem coverDistance_le_add_liftDistances (p : DiscCover M)
    (a b c d : unitDisc) (hbc : p.projection b = p.projection c) :
    coverDistance p (p.projection a) (p.projection d) ≤
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) +
      RiemannDynamics.hyperbolicDistDisk (c : ℂ) (d : ℂ) := by
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨h, hc, hfac, hh⟩ := exists_holomorphic_lift p.holomorphic p.covering
    p.holomorphic c b hbc
  have hd : p.projection (h d) = p.projection d := congrFun hfac d
  calc
    coverDistance p (p.projection a) (p.projection d) =
        coverDistance p (p.projection a) (p.projection (h d)) := by rw [hd]
    _ ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (h d : ℂ) := coverDistance_le p _ _
    _ ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) +
        RiemannDynamics.hyperbolicDistDisk (b : ℂ) (h d : ℂ) :=
      RiemannDynamics.hyperbolicDistDisk_triangle a.2 b.2 (h d).2
    _ ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) +
        RiemannDynamics.hyperbolicDistDisk (c : ℂ) (d : ℂ) := by
      have hbound := disc_distance_nonexpansive hh c d
      rw [hc] at hbound
      linarith

/-- Triangle inequality for the covering-distance definition. -/
theorem coverDistance_triangle (p : DiscCover M) (x y z : M) :
    coverDistance p x z ≤ coverDistance p x y + coverDistance p y z := by
  let S (v w : M) : Set ℝ := {r | ∃ a b : unitDisc,
    p.projection a = v ∧ p.projection b = w ∧
      r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}
  have hne (v w : M) : (S v w).Nonempty := by
    obtain ⟨a, ha⟩ := p.surjective v
    obtain ⟨b, hb⟩ := p.surjective w
    exact ⟨_, a, b, ha, hb, rfl⟩
  have hout : coverDistance p x z - coverDistance p y z ≤ coverDistance p x y := by
    change _ ≤ sInf (S x y)
    apply le_csInf (s := S x y) (hne x y)
    rintro r ⟨a, b, ha, hb, rfl⟩
    have hin : coverDistance p x z -
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ coverDistance p y z := by
      change _ ≤ sInf (S y z)
      apply le_csInf (s := S y z) (hne y z)
      rintro s ⟨c, d, hc, hd, rfl⟩
      have h := coverDistance_le_add_liftDistances p a b c d (hb.trans hc.symm)
      rw [ha, hd] at h
      linarith
    linarith
  linarith

end MCWDClassification
