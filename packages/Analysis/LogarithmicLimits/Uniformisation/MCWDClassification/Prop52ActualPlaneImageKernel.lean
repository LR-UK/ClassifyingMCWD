module
public import MCWDClassification.Prop52NormalizedAnnulusImageKernel
public import MCWDClassification.Prop52ActualAllCoreSeparation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL normalized plane domains exhaust the punctured plane on
compact sets. This derives image exhaustion from the retained annular models,
the source marked-leaf separation, and the proved annular normal-family
classification; it assumes no physical round-annulus containment. -/
theorem eventually_compact_subset_actual_plane_domains
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ (N.planeDomain n : Set ℂ) := by
  obtain ⟨M, l, r, B, t, e, h0, hdata, _, htlim⟩ :=
    C.exists_actual_radial_enclosing_families hc u hu
  have ht (n : ℕ) : 0 < t n := (hdata n).1
  have hB (n : ℕ) : (B n : Set (F.U (n + M + A.cutoff))) = connectedComponentIn
      ((u (n + M + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + M + A.cutoff)) :=
    (hdata n).2.2.1
  have hbase (n : ℕ) : F.orbit z (n + M + A.cutoff) ∈ B n := (hdata n).2.2.2.1
  let a : ∀ n, B n := fun n => ⟨F.orbit z (n + M + A.cutoff), hbase n⟩
  have heS (n : ℕ) : (e n).source = univ := (hdata n).2.2.2.2.2.1
  have heT (n : ℕ) : (e n).target =
      {w : ℂ | Real.exp (-(2 * Real.pi / t n) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} :=
    (hdata n).2.2.2.2.2.2.1
  have heNorm (n : ℕ) : ∀ x : B n,
      ‖e n x‖ = Real.exp (-(2 * Real.pi / t n) * (u (n + M + A.cutoff) x - l)) :=
    (hdata n).2.2.2.2.2.2.2.1
  have heInv (n : ℕ) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target :=
    (hdata n).2.2.2.2.2.2.2.2.2.1
  let ρ : ℕ → ℝ := fun n => Real.exp (-(2 * Real.pi / t n) * (r - l))
  let low : ℕ → ℝ := fun n => ρ n / ‖e n (a n)‖
  let high : ℕ → ℝ := fun n => 1 / ‖e n (a n)‖
  let f : ℕ → ℂ → ℂ := fun n => N.normalizedRadialEmbedding (n + M + A.cutoff) (B n) (e n) (a n)
  have hea (n : ℕ) : e n (a n) ≠ 0 := norm_pos_iff.mp
    (by rw [heNorm]; exact Real.exp_pos _)
  have hdom (n : ℕ) :
      (Prop52NormalizedPlaneData.normalizedRadialDomain (n + M + A.cutoff) (B n) (e n) (a n) : Set ℂ) =
      {ζ : ℂ | low n < ‖ζ‖ ∧ ‖ζ‖ < high n} :=
    Prop52NormalizedPlaneData.normalizedRadialDomain_eq_round _ (B n) (e n) (a n) (ρ n) (hea n) (heT n)
  have hradii (n : ℕ) : (0 < low n ∧ low n < 1) ∧ 1 < high n := by
    have hp : 0 < ‖e n (a n)‖ := norm_pos_iff.mpr (hea n)
    have hT := (e n).map_source ((heS n).symm ▸ mem_univ (a n))
    rw [heT n] at hT
    refine ⟨⟨div_pos (Real.exp_pos _) hp, ?_⟩, ?_⟩
    · exact (div_lt_one hp).mpr hT.1
    · exact (one_lt_div hp).mpr hT.2
  have hq := (A.prop52_base_orbit_height_tendsto u hu).comp (tendsto_add_atTop_nat M)
  have hlim := prop52_normalized_model_radii_expand
    (fun n => u (n + M + A.cutoff) (F.orbit z (n + M + A.cutoff))) t l r
    (c discZero).im h0.1 h0.2 hq htlim (.of_forall ht)
  have hlow (n : ℕ) : low n = Real.exp (-(2 * Real.pi / t n) *
      (r - u (n + M + A.cutoff) (F.orbit z (n + M + A.cutoff)))) :=
    prop52_normalized_model_inner_radius (B n) (u (n + M + A.cutoff))
      (e n) (a n) l r (t n) (heNorm n (a n))
  have hhigh (n : ℕ) : high n = Real.exp ((2 * Real.pi / t n) *
      (u (n + M + A.cutoff) (F.orbit z (n + M + A.cutoff)) - l)) :=
    prop52_normalized_model_outer_radius (B n) (u (n + M + A.cutoff))
      (e n) (a n) l (t n) (heNorm n (a n))
  have hsep : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull (f n '' sphere (0 : ℂ) 1) := by
    have hs := (tendsto_add_atTop_nat M).eventually
      (A.prop52_eventual_normalized_radial_circle_separates_zero u hu D hD N)
    filter_upwards [hs] with n hn
    exact (hn (B n) (hbase n) l r (2 * Real.pi / t n) (ρ n)
      (div_pos Real.two_pi_pos (ht n)) (hB n) (e n) (heS n) (heT n) (heNorm n)).1
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) {ζ : ℂ | low n < ‖ζ‖ ∧ ‖ζ‖ < high n} := by
    rw [← hdom n]
    exact N.normalizedRadialEmbedding_differentiableOn _ (B n) (e n) (a n) (heInv n)
  have hi (n : ℕ) : InjOn (f n) {ζ : ℂ | low n < ‖ζ‖ ∧ ‖ζ‖ < high n} := by
    rw [← hdom n]
    exact N.normalizedRadialEmbedding_injective _ (B n) (e n) (a n) (hea n)
  have hnorm (n : ℕ) : f n 1 = 1 :=
    N.normalizedRadialEmbedding_one _ (B n) (e n) (a n) (heS n) rfl
  have hkernel := prop52_normalized_annulus_compact_image_kernel f low high
    (fun n => (hradii n).1) (fun n => (hradii n).2)
    (hlim.1.congr' (.of_forall fun n => (hlow n).symm))
    (hlim.2.congr' (.of_forall fun n => (hhigh n).symm)) hf hi
    (fun n ζ _ _ => N.normalizedRadialEmbedding_ne_zero _ (B n) (e n) (a n) ζ)
    hnorm hsep K hK hKU
  have hend : ∀ᶠ n in atTop, K ⊆ (N.planeDomain (n + M + A.cutoff) : Set ℂ) := by
    filter_upwards [hkernel] with n hn
    intro w hw
    obtain ⟨ζ, _, rfl⟩ := hn hw
    exact ⟨(e n).symm (e n (a n) * ζ), rfl⟩
  rw [← map_add_atTop_eq_nat (M + A.cutoff), eventually_map]
  simpa only [Nat.add_assoc] using hend

/-- In particular, the FULL physical unit circle is eventually contained
in every normalized plane domain, enabling its exact centred round component. -/
theorem eventually_unit_circle_subset_actual_plane_domains
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, sphere (0 : ℂ) 1 ⊆ (N.planeDomain n : Set ℂ) := by
  apply C.eventually_compact_subset_actual_plane_domains hc u hu D hD N _ (isCompact_sphere 0 1)
  intro ζ hζ
  have hn := mem_sphere_zero_iff_norm.mp hζ
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

