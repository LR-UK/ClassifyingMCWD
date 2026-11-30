module
public import MCWDClassification.External.TauCeti.PointwiseLocallyBoundedLimit
public import MCWDClassification.Prop52OpenDomainFiniteChart
public import MCWDClassification.Prop52ShrinkingAnchorBoundaryEstimates

@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Compact uniform convergence bounds the ENTIRE family, including its
finite head; this is a topological compactness adapter. -/
theorem prop52_uniform_limit_compact_norm_bound
    {K : Set ℂ} (hK : IsCompact K) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ n, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (hc : TendstoUniformlyOn f g atTop K) :
    ∃ M : ℝ, ∀ n z, z ∈ K → ‖f n z‖ ≤ M := by
  classical
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg
  choose B hB using fun n => hK.exists_bound_of_continuousOn (hf n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hc) 1 zero_lt_one)
  obtain ⟨D,hD⟩ := ((Finset.finite_toSet (Finset.range N)).image B).bddAbove
  refine ⟨max D (1+C),?_⟩
  intro n z hz
  by_cases hn : n < N
  · exact (hB n z hz).trans ((hD ⟨n,Finset.mem_coe.mpr (Finset.mem_range.mpr hn),rfl⟩).trans (le_max_left _ _))
  · have hd : ‖f n z-g z‖ ≤ 1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using (hN n (Nat.le_of_not_gt hn) z hz).le
    calc
      ‖f n z‖ = ‖(f n z-g z)+g z‖ := by congr 1; ring
      _ ≤ ‖f n z-g z‖+‖g z‖ := norm_add_le _ _
      _ ≤ 1+C := add_le_add hd (hC z hz)
      _ ≤ max D (1+C) := le_max_right _ _

/-- Finite complex convergence on the punctured disc gives true local
boundedness on the WHOLE disc, by maximum modulus on surrounding circles. -/
theorem prop52_locallyBounded_disc_of_punctured_convergence
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1))
    (hc : TendstoLocallyUniformlyOn f g atTop (ball (0 : ℂ) 1 \ {0})) :
    TauCeti.IsLocallyBoundedOn f (ball 0 1) := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with he | hne
  · subst K; exact ⟨0,fun _ _ hx => False.elim (notMem_empty _ hx)⟩
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hKsub hz)
  obtain ⟨R,hzR,hR1⟩ := exists_between hz1
  have hR : 0 < R := (norm_nonneg _).trans_lt hzR
  have hKU : K ⊆ closedBall (0 : ℂ) R := by
    intro w hw
    exact mem_closedBall_zero_iff.mpr ((hmax hw).trans hzR.le)
  have hcircle : sphere (0 : ℂ) R ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro w hw
    have hn := mem_sphere_zero_iff_norm.mp hw
    refine ⟨mem_ball_zero_iff.mpr (hn.trans_lt hR1),?_⟩
    intro heq
    have hw0 : w = 0 := heq
    rw [hw0,norm_zero] at hn
    exact hR.ne' hn.symm
  have hfc : ∀ n, ContinuousOn (f n) (sphere 0 R) :=
    fun n => (hf n).continuousOn.mono (hcircle.trans sdiff_subset)
  have hgc : ContinuousOn g (sphere 0 R) :=
    (hc.continuousOn (.of_forall fun n => (hf n).continuousOn.mono sdiff_subset)).mono hcircle
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere 0 R)).mp (hc.mono hcircle)
  obtain ⟨M,hM⟩ := prop52_uniform_limit_compact_norm_bound (isCompact_sphere 0 R) f g hfc hgc hu
  refine ⟨M,?_⟩
  intro n w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hf n).diffContOnCl_ball (closedBall_subset_ball hR1)) ?_
    (by rw [closure_ball 0 hR.ne']; exact hKU hw)
  intro x hx
  rw [frontier_ball 0 hR.ne'] at hx
  exact hM n x hx
end MCWDClassification

