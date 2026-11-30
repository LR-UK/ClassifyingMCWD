module
public import MCWDClassification.SurfaceSchwarzEquality
public import MCWDClassification.SurfaceDistortionEstimate
public import MCWDClassification.CoveringDescent

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Theorem 2.3, including both directions of the covering equality case.
The shared coordinate expression for distortion is used. -/
theorem theorem_2_3 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ∀ x, hyperbolicDistortion p q f x ≤ 1 ∧
      (hyperbolicDistortion p q f x = 1 ↔ IsCoveringMap f ∧ Surjective f) := by
  intro x
  refine ⟨hyperbolicDistortion_le_one p q hf x, ?_⟩
  constructor
  · intro he
    obtain ⟨p', _, hc, hs⟩ := exists_covering_composite_of_distortion_eq_one p q hf x he
    have hloc := (localHomeomorph_surjective_of_distortion_eq_one p q hf x he).1
    let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace ℂ N
    exact ⟨covering_of_covering_composite p'.holomorphic.continuous p'.surjective hloc hs hc, hs⟩
  · intro h
    exact hyperbolicDistortion_eq_one_of_covering p q hf h.1 x

/-- Author-corrected Theorem 2.4, using the cited divided-difference proof
and the covering equality case to establish strictness. -/
theorem theorem_2_4 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnot : ¬ (IsCoveringMap f ∧ Surjective f)) (z w : M) :
    RiemannDynamics.hyperbolicDistDisk
      (hyperbolicDistortion p q f z : ℂ) (hyperbolicDistortion p q f w : ℂ) ≤
        2 * coverDistance p z w := by
  have hstrict (x : M) : hyperbolicDistortion p q f x < 1 :=
    lt_of_le_of_ne (hyperbolicDistortion_le_one p q hf x)
      (fun he => hnot ((theorem_2_3 p q hf x).2.mp he))
  exact hyperbolicDistortion_distance_bound_of_lt_one p q hf z w (hstrict z) (hstrict w)

end MCWDClassification
