module
public import MCWDClassification.Sections.Section02Schwarz
public import MCWDClassification.Sections.Section03
public import MCWDClassification.Sections.Section03Series
public import MCWDClassification.Dynamics
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
open Set Function Filter
open scoped Manifold BigOperators Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Lemma 3.2: the covering case is trivial; otherwise apply the paper's
logarithmic calculation to Theorem 2.4. -/
theorem lemma_3_2 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z w : M) :
    Real.exp (-2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) ≤
      1 - hyperbolicDistortion p q f z ∧
    1 - hyperbolicDistortion p q f z ≤
      Real.exp (2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) := by
  by_cases hcover : IsCoveringMap f ∧ Surjective f
  · have hz := hyperbolicDistortion_eq_one_of_covering p q hf hcover.1 z
    have hw := hyperbolicDistortion_eq_one_of_covering p q hf hcover.1 w
    simp only [hz, hw, sub_self, mul_zero, le_refl, and_self]
  · have hstrict (x : M) : hyperbolicDistortion p q f x < 1 :=
      lt_of_le_of_ne (hyperbolicDistortion_le_one p q hf x)
        (fun he => hcover ((theorem_2_3 p q hf x).2.mp he))
    simpa only [neg_mul] using distortion_defect_bounds
      (hyperbolicDistortion_nonneg p q f z) (hstrict z)
      (hyperbolicDistortion_nonneg p q f w) (hstrict w)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (coverDistance_nonneg p z w))
      (theorem_2_4 p q hf hcover z w)

/-- The two uniform comparisons in Proposition 3.3, following the
Schwarz–Pick contraction along orbits in the manuscript. -/
theorem orbit_distortion_defect_bounds (F : HyperbolicSystem) (z w : F.U 0) (n : ℕ) :
    Real.exp (-2 * F.orbitDistance 0 z w) * (1 - F.distortion n w) ≤
      1 - F.distortion n z ∧
    1 - F.distortion n z ≤ Real.exp (2 * F.orbitDistance 0 z w) * (1 - F.distortion n w) := by
  have h := lemma_3_2 (F.discCover n) (F.discCover (n + 1)) (F.holomorphic n)
    (F.orbit z n) (F.orbit w n)
  change Real.exp (-2 * F.orbitDistance n z w) * (1 - F.distortion n w) ≤
    1 - F.distortion n z ∧ 1 - F.distortion n z ≤
      Real.exp (2 * F.orbitDistance n z w) * (1 - F.distortion n w) at h
  have hd := F.orbitDistance_le_initial n z w
  have hn := F.distortion_defect_nonneg n w
  constructor
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hn).trans h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hn)

/-- Proposition 3.3: apply the two uniform comparisons to the three
series alternatives, exactly as in the paper. -/
theorem proposition_3_3 (F : HyperbolicSystem) (z w : F.U 0) :
    (∀ n : ℕ,
      Real.exp (-2 * F.orbitDistance 0 z w) * (1 - F.distortion n w) ≤
        1 - F.distortion n z ∧
      1 - F.distortion n z ≤
        Real.exp (2 * F.orbitDistance 0 z w) * (1 - F.distortion n w)) ∧
    (Summable (fun n => 1 - F.distortion n z) ↔
      Summable (fun n => 1 - F.distortion n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n w)) atTop atTop) ∧
    (Set.Finite {n | 1 - F.distortion n z ≠ 0} ↔
      Set.Finite {n | 1 - F.distortion n w ≠ 0}) := by
  have hz := fun n => F.distortion_defect_nonneg n z
  have hw := fun n => F.distortion_defect_nonneg n w
  have hab := fun n => (orbit_distortion_defect_bounds F z w n).2
  have hd : F.orbitDistance 0 w z = F.orbitDistance 0 z w := coverDistance_comm _ _ _
  have hba : ∀ n, 1 - F.distortion n w ≤
      Real.exp (2 * F.orbitDistance 0 z w) * (1 - F.distortion n z) := by
    intro n
    simpa only [hd] using (orbit_distortion_defect_bounds F w z n).2
  have hsum := summable_iff_of_two_sided_bounds hz hw hab hba
  refine ⟨orbit_distortion_defect_bounds F z w, hsum, ?_,
    finite_nonzero_iff_of_two_sided_bounds hz hw hab hba⟩
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg hz,
    ← not_summable_iff_tendsto_nat_atTop_of_nonneg hw]
  exact not_congr hsum

end MCWDClassification
