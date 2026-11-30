module
public import MCWDClassification.CoverPathLength
public import MCWDClassification.LoopLifting

@[expose] public section
open Set Function
open scoped Manifold unitInterval ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Endpoint distance is bounded by hyperbolic path length. -/
theorem disc_distance_le_pathLength {a b : unitDisc} (Γ : Path a b) :
    ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)) ≤ discPathLength Γ := by
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  have h := eVariationOn.edist_le (Γ : I → unitDisc) (s := univ)
    (x := 0) (y := 1) (mem_univ _) (mem_univ _)
  rw [Γ.source, Γ.target, edist_dist] at h
  exact h

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Pointwise lifting identities suffice for equality of lengths, independently
of the endpoint casts used to package the two paths. -/
theorem hyperbolicPathLength_eq_of_lift (p : DiscCover M) {x y : M} (γ : Path x y)
    {a b : unitDisc} (Γ : Path a b) (h : ∀ t : I, p.projection (Γ t) = γ t) :
    hyperbolicPathLength p γ = discPathLength Γ := by
  calc
    hyperbolicPathLength p γ = hyperbolicPathLength p (Γ.map p.continuous) := by
      let := coverMetricSpace p
      change eVariationOn (γ : I → M) univ = eVariationOn (fun t => p.projection (Γ t)) univ
      apply congrArg (fun f : I → M => eVariationOn f univ)
      funext t
      exact (h t).symm
    _ = discPathLength Γ := hyperbolicPathLength_map p Γ

/-- The reverse inequality in Lemma 2.11: lift each nontrivial loop,
compare the minimum fibre distance with its endpoint distance, then its length. -/
theorem half_fibre_minimum_le_injectivityRadius (p : DiscCover M) (a : unitDisc) (d : ℝ)
    (hmin : ∀ b : unitDisc, p.projection b = p.projection a → b ≠ a →
      d ≤ RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)) :
    ENNReal.ofReal d / 2 ≤ injectivityRadius p (p.projection a) := by
  unfold injectivityRadius
  apply le_iInf
  intro γ
  obtain ⟨b, hb, hne, Γ, hΓ⟩ := exists_nonclosed_loop_lift p a γ.val γ.property
  have hl : ENNReal.ofReal d ≤ hyperbolicPathLength p γ.val := by
    rw [hyperbolicPathLength_eq_of_lift p γ.val Γ hΓ]
    exact (ENNReal.ofReal_le_ofReal (hmin b hb hne)).trans (disc_distance_le_pathLength Γ)
  gcongr

end MCWDClassification
