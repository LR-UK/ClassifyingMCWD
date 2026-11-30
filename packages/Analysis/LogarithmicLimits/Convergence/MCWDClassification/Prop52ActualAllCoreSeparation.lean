module
public import MCWDClassification.Prop52CoreCircleSeparation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Source condition(c), together with the actual radial model, gives
separation of zero by EVERY core circle of the same normalized embedding.
No extra separation or orientation hypothesis is imposed on these circles. -/
theorem prop52_eventual_all_normalized_radial_circles_separate_zero
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, ∀ (B : TopologicalSpace.Opens (F.U (n + A.cutoff)))
      (ha : F.orbit z (n + A.cutoff) ∈ B) (l r k ρ : ℝ), 0 < k →
      (B : Set (F.U (n + A.cutoff))) = connectedComponentIn
        ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) →
      ∀ e : OpenPartialHomeomorph B ℂ, e.source = univ →
        e.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} →
        (∀ x : B, ‖e x‖ = Real.exp (-k * (u (n + A.cutoff) x - l))) →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target →
        ∀ s : ℝ, 0 < s →
          ρ / ‖e ⟨F.orbit z (n + A.cutoff), ha⟩‖ < s →
          s < 1 / ‖e ⟨F.orbit z (n + A.cutoff), ha⟩‖ →
          (0 : ℂ) ∈ TauCeti.filledHull
            ((N.normalizedRadialEmbedding (n + A.cutoff) B e
              ⟨F.orbit z (n + A.cutoff), ha⟩) '' sphere (0 : ℂ) s) := by
  filter_upwards [A.prop52_eventual_normalized_radial_circle_separates_zero u hu D hD N]
    with n hn
  intro B ha l r k ρ hk hB e heS heT heNorm heInv s hs hls hsr
  let a : B := ⟨F.orbit z (n + A.cutoff), ha⟩
  have hea : e a ≠ 0 := norm_pos_iff.mp (by rw [heNorm]; exact Real.exp_pos _)
  have hdom := Prop52NormalizedPlaneData.normalizedRadialDomain_eq_round
    (n + A.cutoff) B e a ρ hea heT
  have haT : e a ∈ e.target := e.map_source (heS.symm ▸ mem_univ a)
  rw [heT] at haT
  have hepos : 0 < ‖e a‖ := norm_pos_iff.mpr hea
  have hl1 : ρ / ‖e a‖ < 1 := by
    rw [div_lt_iff₀ hepos, one_mul]
    exact haT.1
  have h1r : 1 < 1 / ‖e a‖ := by
    rw [lt_div_iff₀ hepos, one_mul]
    exact haT.2
  have hf : DifferentiableOn ℂ (N.normalizedRadialEmbedding (n + A.cutoff) B e a)
      {ζ : ℂ | ρ / ‖e a‖ < ‖ζ‖ ∧ ‖ζ‖ < 1 / ‖e a‖} := by
    rw [← hdom]
    exact N.normalizedRadialEmbedding_differentiableOn _ B e a heInv
  have hi : InjOn (N.normalizedRadialEmbedding (n + A.cutoff) B e a)
      {ζ : ℂ | ρ / ‖e a‖ < ‖ζ‖ ∧ ‖ζ‖ < 1 / ‖e a‖} := by
    rw [← hdom]
    exact N.normalizedRadialEmbedding_injective _ B e a hea
  have hbase : (0 : ℂ) ∈ TauCeti.filledHull
      ((N.normalizedRadialEmbedding (n + A.cutoff) B e a) '' sphere (0 : ℂ) 1) :=
    (hn B ha l r k ρ hk hB e heS heT heNorm).1
  exact (prop52_univalent_annulus_core_separation _ _ _ hf hi
    (fun ζ _ => N.normalizedRadialEmbedding_ne_zero _ B e a ζ)
    1 s zero_lt_one hs hl1 h1r hls hsr).mp hbase
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
