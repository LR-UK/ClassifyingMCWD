module
public import MCWDClassification.Prop52ActualRadialMovingKernel
public import MCWDClassification.Prop52ActualCompactRadialFamilies
public import MCWDClassification.Prop52CenteredRoundComponents

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL based preimages of the ONE maximal physical centred round
regions contain every compact convex part of the retained limiting full
coordinate domain through0. Uniform harmonic margins, actual models and the
moving normal-family kernel discharge this inclusion; it is not assumed. -/
theorem eventual_compact_coordinate_subset_maximal_round_preimage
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
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K) :
    ∀ᶠ n in atTop, K ⊆ connectedComponentIn
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
        prop52MaximalRoundRegion (N.planeDomain (n + A.cutoff))) 0 := by
  obtain ⟨M, l, r, δ, B, t, e, hδ, _, hdata, htlim⟩ :=
    C.exists_actual_compact_radial_families hc u hu K hK hKc hKt h0K
  have ht (n : ℕ) : 0 < t n := (hdata n).1
  have hB (n : ℕ) : (B n : Set (F.U (n+M+A.cutoff))) = connectedComponentIn
      ((u (n+M+A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n+M+A.cutoff)) := (hdata n).2.1
  have hbase (n : ℕ) : F.orbit z (n+M+A.cutoff) ∈ B n := (hdata n).2.2.1
  have hpoints (n : ℕ) : ∀ ζ ∈ K, C.fullPoint (n+M) ζ ∈ B n ∧
      l+δ ≤ u (n+M+A.cutoff) (C.fullPoint (n+M) ζ) ∧
      u (n+M+A.cutoff) (C.fullPoint (n+M) ζ) ≤ r-δ := (hdata n).2.2.2.1
  have heS (n : ℕ) : (e n).source = univ := (hdata n).2.2.2.2.1
  have heT (n : ℕ) : (e n).target =
      {w : ℂ | Real.exp (-(2*Real.pi/t n)*(r-l)) < ‖w‖ ∧ ‖w‖ < 1} := (hdata n).2.2.2.2.2.1
  have heNorm (n : ℕ) : ∀ x : B n,
      ‖e n x‖ = Real.exp (-(2*Real.pi/t n)*(u (n+M+A.cutoff) x-l)) := (hdata n).2.2.2.2.2.2.1
  have heInv (n : ℕ) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n).symm (e n).target :=
    (hdata n).2.2.2.2.2.2.2.2
  let x : ∀ n, K → B n := fun n ζ => ⟨C.fullPoint (n+M) ζ, (hpoints n ζ ζ.property).1⟩
  have hfull := A.prop52_eventual_full_circles_for_actual_radial_points u hu D hD N
    M l r δ hδ B hbase hB t ht htlim e heS heT heNorm heInv x
    (fun n ζ => (hpoints n ζ ζ.property).2)
  have hcircle : ∀ᶠ n in atTop, ∀ ζ ∈ K, ∀ w : ℂ,
      ‖w‖ = ‖C.projectedCoordinate N n ζ‖ → w ∈ (N.planeDomain (n+A.cutoff) : Set ℂ) := by
    rw [← map_add_atTop_eq_nat M, eventually_map]
    filter_upwards [hfull] with n hn
    intro ζ hζ w hw
    apply hn ⟨ζ, hζ⟩
    simpa only [x, C.embedding_fullPoint, mem_ofPred_eq] using hw
  filter_upwards [hcircle, C.eventually_compact_subset_full_domains hc K hK hKt] with n hn hdom
  have hsub : (C.projectedCoordinate N n) '' K ⊆ prop52RoundEnvelope (N.planeDomain (n+A.cutoff)) := by
    rintro w ⟨ζ, hζ, rfl⟩
    exact (prop52_roundEnvelope_norm_iff _ _).mpr (hn ζ hζ)
  have himage : IsPreconnected ((C.projectedCoordinate N n) '' K) :=
    hKc.isPreconnected.image _ (((N.holomorphic (n+A.cutoff)).comp_mdifferentiableOn
      (C.fullPoint_mdifferentiableOn n)).continuousOn.mono hdom)
  have h1 : (1 : ℂ) ∈ (C.projectedCoordinate N n) '' K := by
    refine ⟨0, h0K, ?_⟩
    rw [← C.embedding_fullPoint, C.fullPoint_zero, N.base_one]
  have hmax := himage.subset_connectedComponentIn h1 hsub
  apply hKc.isPreconnected.subset_connectedComponentIn h0K
  intro ζ hζ
  exact ⟨hdom hζ, hmax (mem_image_of_mem _ hζ)⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

