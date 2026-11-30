module
public import MCWDClassification.Prop52FullCoordinateHarmonicPullbacks

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Compact local-uniform control puts all actual images in any prescribed
open neighbourhood of the limiting compact image. -/
theorem prop52_eventual_compact_mapsTo_open
    {α β : Type*} [TopologicalSpace α] [MetricSpace β]
    {F : ℕ → α → β} {f : α → β} {S K : Set α} {V : Set β}
    (hconv : TendstoLocallyUniformlyOn F f atTop S) (hf : ContinuousOn f S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hV : IsOpen V) (himage : MapsTo f K V) :
    ∀ᶠ n in atTop, MapsTo (F n) K V := by
  have hcompact : IsCompact (f '' K) := hK.image_of_continuousOn (hf.mono hKS)
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_thickening_subset_open hV himage.image_subset
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hconv.mono hKS)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) δ hδ] with n hn
  intro x hx
  apply hthick
  exact mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, by simpa only [dist_comm] using hn x hx⟩
end MCWDClassification

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- The actual surface point in the full coordinate, using a harmless total
extension outside the actual full strip/half-plane. -/
def fullPoint (C : Prop52FullCoordinateData A) (n : ℕ) (ζ : ℂ) : F.U (n + A.cutoff) :=
  discMapExtension (P.cover (n + A.cutoff)).projection ((C.planeChart n).symm ζ)

/-- Both actual extensions agree even outside the chart, where both use0. -/
theorem fullPoint_eq_cover_discInverse (C : Prop52FullCoordinateData A) (n : ℕ) (ζ : ℂ) :
    C.fullPoint n ζ = (P.cover (n + A.cutoff)).projection (C.discInverse n ζ) := by
  classical
  unfold fullPoint discInverse discMapExtension
  split_ifs <;> rfl

/-- The actual normalized orbit point is the full-coordinate origin. -/
theorem fullPoint_zero (C : Prop52FullCoordinateData A) (n : ℕ) :
    C.fullPoint n 0 = F.orbit z (n + A.cutoff) := by
  have h0 : (0 : ℂ) ∈ (C.planeChart n).source := by
    rw [C.planeChart_source]
    exact mem_ball_self zero_lt_one
  have hleft := (C.planeChart n).left_inv h0
  rw [C.planeChart_apply, C.zero] at hleft
  unfold fullPoint
  rw [hleft]
  change discMapExtension (P.cover (n + A.cutoff)).projection (discZero : ℂ) = _
  rw [discMapExtension_coe, P.cover_zero]

/-- Holomorphicity of the actual surface-valued full-coordinate cover. -/
theorem fullPoint_mdifferentiableOn (C : Prop52FullCoordinateData A) (n : ℕ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.fullPoint n) (C.planeChart n).target := by
  have hi : DifferentiableOn ℂ (C.planeChart n).symm (C.planeChart n).target := by
    simpa only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_target] using
      (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm isOpen_ball (C.injective n)
  have hp := discMapExtension_mdifferentiableOn (P.cover (n + A.cutoff)).projection (P.cover (n + A.cutoff)).holomorphic
  have hm : MapsTo (C.planeChart n).symm (C.planeChart n).target (ball (0 : ℂ) 1) := by
    simpa only [C.planeChart_source] using (C.planeChart n).mapsTo_symm
  exact hp.comp hi.mdifferentiableOn hm

/-- This is exactly the physical plane projection in the SAME embedding. -/
theorem embedding_fullPoint (C : Prop52FullCoordinateData A)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (ζ : ℂ) :
    N.embedding (n + A.cutoff) (C.fullPoint n ζ) = C.projectedCoordinate N n ζ := rfl

/-- The SAME actual harmonic heights converge on arbitrary compact parts of
the retained full strip/half-plane, with the exact affine height normalization. -/
theorem fullPoint_heights_tendstoLocallyUniformlyOn
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    TendstoLocallyUniformlyOn (fun n ζ => u (n + A.cutoff) (C.fullPoint n ζ))
      (fun ζ : ℂ => (c discZero).im * (ζ.im + 1)) atTop (retainedPlaneChart A hc).target := by
  have hconv := Complex.imCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (C.actual_full_coordinate_pullbacks_tendstoLocallyUniformlyOn hc)
  have heq (n : ℕ) (ζ : ℂ) :
      u (n + A.cutoff) (C.fullPoint n ζ) = (c (G (n + A.cutoff) (C.discInverse n ζ))).im := by
    rw [fullPoint_eq_cover_discInverse, hu]
  have hconv' := hconv.congr (fun n ζ _ => (heq n ζ).symm)
  apply hconv'.congr_right
  intro ζ hζ
  change (c discZero + ((c discZero).im : ℂ) * ζ).im = (c discZero).im * (ζ.im + 1)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

