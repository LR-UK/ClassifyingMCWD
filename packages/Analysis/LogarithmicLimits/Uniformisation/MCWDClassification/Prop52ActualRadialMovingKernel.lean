module
public import MCWDClassification.Prop52UniformMovingImageKernel
public import MCWDClassification.Prop52RadialRelativeDepths
public import MCWDClassification.Prop52ActualAllCoreSeparation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Actual compact harmonic margins force full physical circles through
all selected points into the actual plane domains, uniformly. All core
separation is derived from source(c); the varying-target kernel is proved. -/
theorem prop52_eventual_full_circles_for_actual_radial_points
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) (M : ℕ) (l r δ : ℝ) (hδ : 0 < δ)
    (B : ∀ n, TopologicalSpace.Opens (F.U (n + M + A.cutoff)))
    (ha : ∀ n, F.orbit z (n + M + A.cutoff) ∈ B n)
    (hB : ∀ n, (B n : Set (F.U (n + M + A.cutoff))) = connectedComponentIn
      ((u (n + M + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + M + A.cutoff)))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (htlim : Tendsto t atTop (𝓝 0))
    (e : ∀ n, OpenPartialHomeomorph (B n) ℂ)
    (heS : ∀ n, (e n).source = univ)
    (heT : ∀ n, (e n).target =
      {w : ℂ | Real.exp (-(2 * Real.pi / t n) * (r-l)) < ‖w‖ ∧ ‖w‖ < 1})
    (heNorm : ∀ n x, ‖e n x‖ = Real.exp (-(2 * Real.pi / t n) * (u (n + M + A.cutoff) x-l)))
    (heInv : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target)
    {α : Type*} (x : ∀ n, α → B n)
    (hmargins : ∀ n a, l+δ ≤ u (n + M + A.cutoff) (x n a) ∧
      u (n + M + A.cutoff) (x n a) ≤ r-δ) :
    ∀ᶠ n in atTop, ∀ a : α,
      {w : ℂ | ‖w‖ = ‖N.embedding (n + M + A.cutoff) (x n a)‖} ⊆
        (N.planeDomain (n + M + A.cutoff) : Set ℂ) := by
  let base : ∀ n, B n := fun n => ⟨F.orbit z (n + M + A.cutoff), ha n⟩
  let ρ n := Real.exp (-(2 * Real.pi / t n) * (r-l))
  let low n := ρ n / ‖e n (base n)‖
  let high n := 1 / ‖e n (base n)‖
  let f n := N.normalizedRadialEmbedding (n + M + A.cutoff) (B n) (e n) (base n)
  let p n a := e n (x n a) / e n (base n)
  have henz (n : ℕ) (y : B n) : e n y ≠ 0 := norm_pos_iff.mp
    (by rw [heNorm]; exact Real.exp_pos _)
  have hdom (n : ℕ) :
      (Prop52NormalizedPlaneData.normalizedRadialDomain (n + M + A.cutoff) (B n) (e n) (base n) : Set ℂ) =
      {w : ℂ | low n < ‖w‖ ∧ ‖w‖ < high n} :=
    Prop52NormalizedPlaneData.normalizedRadialDomain_eq_round _ (B n) (e n) (base n) (ρ n)
      (henz n _) (heT n)
  have hp (n : ℕ) (a : α) : low n < ‖p n a‖ ∧ ‖p n a‖ < high n := by
    change p n a ∈ {w : ℂ | low n < ‖w‖ ∧ ‖w‖ < high n}
    rw [← hdom n]
    change e n (base n) * (e n (x n a) / e n (base n)) ∈ (e n).target
    rw [mul_div_cancel₀ _ (henz n _)]
    exact (e n).map_source ((heS n).symm ▸ mem_univ _)
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) {w : ℂ | low n < ‖w‖ ∧ ‖w‖ < high n} := by
    rw [← hdom n]
    exact N.normalizedRadialEmbedding_differentiableOn _ (B n) (e n) (base n) (heInv n)
  have hi (n : ℕ) : InjOn (f n) {w : ℂ | low n < ‖w‖ ∧ ‖w‖ < high n} := by
    rw [← hdom n]
    exact N.normalizedRadialEmbedding_injective _ (B n) (e n) (base n) (henz n _)
  have hlow (n : ℕ) : 0 < low n := div_pos (Real.exp_pos _)
    (norm_pos_iff.mpr (henz n _))
  have hdep := prop52_uniform_exponential_radial_depth_limits (univ : Set α)
    (fun n a => u (n+M+A.cutoff) (x n a)) t l r δ hδ htlim (.of_forall ht)
    (.of_forall fun n a _ => hmargins n a)
  have hrel₁ (n : ℕ) (a : α) : low n / ‖p n a‖ =
      Real.exp (-(2*Real.pi/t n) * (r-u (n+M+A.cutoff) (x n a))) :=
    prop52_normalized_relative_inner_radius (B n) (u (n+M+A.cutoff))
      (e n) (base n) (x n a) l r (t n) (henz n _) (henz n _) (heNorm n _)
  have hrel₂ (n : ℕ) (a : α) : high n / ‖p n a‖ =
      Real.exp ((2*Real.pi/t n) * (u (n+M+A.cutoff) (x n a)-l)) :=
    prop52_normalized_relative_outer_radius (B n) (u (n+M+A.cutoff))
      (e n) (base n) (x n a) l (t n) (henz n _) (henz n _) (heNorm n _)
  have hdepth₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a ∈ (univ : Set α), low n / ‖p n a‖ < ε := by
    intro ε hε
    filter_upwards [hdep.1 ε hε] with n hn
    intro a ha
    rw [hrel₁]
    exact hn a ha
  have hdepth₂ : ∀ Q : ℝ, ∀ᶠ n in atTop, ∀ a ∈ (univ : Set α), Q < high n / ‖p n a‖ := by
    intro Q
    filter_upwards [hdep.2 Q] with n hn
    intro a ha
    rw [hrel₂]
    exact hn a ha
  have hsep : ∀ᶠ n in atTop, ∀ a ∈ (univ : Set α),
      (0 : ℂ) ∈ TauCeti.filledHull (f n '' sphere (0 : ℂ) ‖p n a‖) := by
    have hall := (tendsto_add_atTop_nat M).eventually
      (A.prop52_eventual_all_normalized_radial_circles_separate_zero u hu D hD N)
    filter_upwards [hall] with n hn
    intro a _
    exact hn (B n) (ha n) l r (2*Real.pi/t n) (ρ n)
      (div_pos Real.two_pi_pos (ht n)) (hB n) (e n) (heS n) (heT n) (heNorm n) (heInv n)
      ‖p n a‖ ((hlow n).trans (hp n a).1) (hp n a).1 (hp n a).2
  have hkernel := prop52_uniform_full_circles_at_deep_annular_points (univ : Set α)
    f low high p hlow (fun n a _ => hp n a) hf hi
    (fun n w _ _ => N.normalizedRadialEmbedding_ne_zero _ (B n) (e n) (base n) w)
    hdepth₁ hdepth₂ hsep
  filter_upwards [hkernel] with n hn
  intro a w hw
  have hfx : f n (p n a) = N.embedding (n+M+A.cutoff) (x n a) := by
    change N.embedding (n+M+A.cutoff) (((e n).symm (e n (base n) * (e n (x n a) / e n (base n)))) : F.U (n+M+A.cutoff)) = _
    rw [mul_div_cancel₀ _ (henz n _), (e n).left_inv ((heS n).symm ▸ mem_univ _)]
  have hw' : ‖w‖ = ‖f n (p n a)‖ := hw.trans (congrArg norm hfx).symm
  obtain ⟨v, _, rfl⟩ := hn a (mem_univ a) hw'
  exact ⟨(e n).symm (e n (base n)*v), rfl⟩
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

