module
public import MCWDClassification.Prop52ActualHyperbolicStripConvergence
public import MCWDClassification.Prop52RetainedHarmonicNormalization

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Retain the exact upper height, needed when the constructed coordinate
family must be reflected to match the retained harmonic potential. -/
theorem prop52_normalized_strip_explicit_height (a : Circle) (x : ℝ) :
    0 < Real.pi / (boundaryStrip a x 0).im - 1 ∧
    (fun z : ℂ => (boundaryStrip a x z - boundaryStrip a x 0) /
      ((boundaryStrip a x 0).im : ℂ)) '' ball (0 : ℂ) 1 =
      {w : ℂ | -1 < w.im ∧ w.im < Real.pi / (boundaryStrip a x 0).im - 1} := by
  have h0 := boundaryStrip_mapsTo a x (show (0 : ℂ) ∈ ball 0 1 by simp)
  have hraw : boundaryStrip a x '' ball (0 : ℂ) 1 = translationStrip Real.pi := by
    apply Subset.antisymm (boundaryStrip_mapsTo a x).image_subset
    intro w hw
    exact ⟨boundaryStripInv a x w, boundaryStripInv_mapsTo a x hw,
      boundaryStrip_boundaryStripInv a x hw⟩
  refine ⟨by have h : 1 < Real.pi / (boundaryStrip a x 0).im := (lt_div_iff₀ h0.1).mpr (by simpa using h0.2); linarith, ?_⟩
  have hform : (fun z : ℂ => (boundaryStrip a x z - boundaryStrip a x 0) /
      ((boundaryStrip a x 0).im : ℂ)) =
      (fun w : ℂ => (w - boundaryStrip a x 0) * ((((boundaryStrip a x 0).im)⁻¹ : ℝ) : ℂ)) ∘
        boundaryStrip a x := by
    funext z
    simp only [Function.comp_apply, div_eq_mul_inv, Complex.ofReal_inv]
  rw [hform, image_comp, hraw]
  exact prop52_affine_normalization_strip_image (boundaryStrip a x 0) Real.pi h0

/-- Reflection followed by the positive height rescaling preserves the
normalisation lower-boundary-1, with exact new upper height1/H. -/
theorem prop52_reflect_normalized_strip_image (H : ℝ) (hH : 0 < H) :
    (fun z : ℂ => -z / (H : ℂ)) '' {z : ℂ | -1 < z.im ∧ z.im < H} =
      {w : ℂ | -1 < w.im ∧ w.im < 1 / H} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [mem_ofPred_eq, Complex.div_ofReal_im, Complex.neg_im]
    constructor
    · apply (lt_div_iff₀ hH).mpr
      linarith [hz.2]
    · exact div_lt_div_of_pos_right (by linarith [hz.1]) hH
  · intro hw
    let z : ℂ := -w * (H : ℂ)
    have hz : -1 < z.im ∧ z.im < H := by
      have hmul := (lt_div_iff₀ hH).mp hw.2
      dsimp [z]
      simp only [Complex.mul_im, Complex.neg_im, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_add]
      constructor <;> nlinarith [hw.1]
    refine ⟨z, hz, ?_⟩
    dsimp [z]
    field_simp [Complex.ofReal_ne_zero.mpr hH.ne']

/-- The exact upper strip heights converge for the actual converging
finite endpoint parameters. -/
theorem prop52_strip_upper_heights_tendsto
    {ι : Type*} {l : Filter ι} {a : ι → Circle} {b : Circle}
    {x : ι → ℝ} {y : ℝ} (ha : Tendsto a l (𝓝 b)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => Real.pi / (boundaryStrip (a i) (x i) 0).im - 1) l
      (𝓝 (Real.pi / (boundaryStrip b y 0).im - 1)) := by
  have hp : Tendsto (fun i => ((a i, x i), discZero)) l (𝓝 ((b, y), discZero)) :=
    (ha.prodMk_nhds hx).prodMk_nhds tendsto_const_nhds
  have hbase := prop52_boundaryStrip_jointly_continuous.continuousAt.tendsto.comp hp
  change Tendsto (fun i => boundaryStrip (a i) (x i) 0) l (𝓝 (boundaryStrip b y 0)) at hbase
  have him := Complex.continuous_im.continuousAt.tendsto.comp hbase
  have h0 := boundaryStrip_mapsTo b y (show (0 : ℂ) ∈ ball 0 1 by simp)
  exact (tendsto_const_nhds.div him h0.1.ne').sub tendsto_const_nhds

/-- Reflecting the SAME full strip coordinate family preserves local
uniform convergence; the height rescaling is derived from endpoint data. -/
theorem prop52_reflected_strip_coordinates_tendsto
    {ι : Type*} {l : Filter ι} {a : ι → Circle} {b : Circle}
    {x : ι → ℝ} {y : ℝ} (ha : Tendsto a l (𝓝 b)) (hx : Tendsto x l (𝓝 y)) :
    TendstoLocallyUniformly
      (fun i (z : unitDisc) =>
        -((boundaryStrip (a i) (x i) z - boundaryStrip (a i) (x i) 0) /
          ((boundaryStrip (a i) (x i) 0).im : ℂ)) /
          ((Real.pi / (boundaryStrip (a i) (x i) 0).im - 1 : ℝ) : ℂ))
      (fun z : unitDisc =>
        -((boundaryStrip b y z - boundaryStrip b y 0) /
          ((boundaryStrip b y 0).im : ℂ)) /
          ((Real.pi / (boundaryStrip b y 0).im - 1 : ℝ) : ℂ)) l := by
  have hF := prop52_normalized_strip_coordinates_tendsto ha hx
  have hH := prop52_strip_upper_heights_tendsto ha hx
  have hHC := Complex.continuous_ofReal.continuousAt.tendsto.comp hH
  have hconst : TendstoLocallyUniformly
      (fun i (_ : unitDisc) => ((Real.pi / (boundaryStrip (a i) (x i) 0).im - 1 : ℝ) : ℂ))
      (fun _ => ((Real.pi / (boundaryStrip b y 0).im - 1 : ℝ) : ℂ)) l :=
    hHC.tendstoUniformly_const.tendstoLocallyUniformly
  have hcont : Continuous (fun z : unitDisc =>
      (boundaryStrip b y z - boundaryStrip b y 0) / ((boundaryStrip b y 0).im : ℂ)) :=
    (prop52_normalized_strip_geometry b y).1.continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property)
  have hne : ((Real.pi / (boundaryStrip b y 0).im - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (prop52_normalized_strip_explicit_height b y).1.ne'
  exact hF.neg.div₀ hconst hcont.neg continuous_const (fun _ => hne)

/-- Exact imaginary coordinate of the normalised full strip formula. -/
theorem prop52_normalized_strip_im (a : Circle) (x : ℝ) (z : ℂ) :
    ((boundaryStrip a x z - boundaryStrip a x 0) / ((boundaryStrip a x 0).im : ℂ)).im =
      (boundaryStrip a x z).im / (boundaryStrip a x 0).im - 1 := by
  have h0 := boundaryStrip_mapsTo a x (show (0 : ℂ) ∈ ball 0 1 by simp)
  simp only [Complex.div_ofReal_im, Complex.sub_im]
  field_simp [h0.1.ne']

/-- Exact imaginary coordinate after the derived reflection and rescaling. -/
theorem prop52_reflected_normalized_strip_im (a : Circle) (x : ℝ) (z : ℂ) :
    (-((boundaryStrip a x z - boundaryStrip a x 0) / ((boundaryStrip a x 0).im : ℂ)) /
      ((Real.pi / (boundaryStrip a x 0).im - 1 : ℝ) : ℂ)).im =
      (Real.pi - (boundaryStrip a x z).im) / (Real.pi - (boundaryStrip a x 0).im) - 1 := by
  have h0 := boundaryStrip_mapsTo a x (show (0 : ℂ) ∈ ball 0 1 by simp)
  have hh : Real.pi - (boundaryStrip a x 0).im ≠ 0 := sub_ne_zero.mpr (ne_of_gt h0.2)
  simp only [Complex.div_ofReal_im, Complex.neg_im, Complex.sub_im]
  field_simp [h0.1.ne', hh]
  ring

end MCWDClassification
