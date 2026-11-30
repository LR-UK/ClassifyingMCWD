module
public import MCWDClassification.Prop52CayleyParameterConvergence
public import MCWDClassification.BoundaryStripCoordinates

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
noncomputable section
namespace MCWDClassification

/-- Joint continuity of the established strip formula in both endpoint
parameters and the interior point. The logarithm stays in the upper half-plane. -/
theorem prop52_boundaryStrip_jointly_continuous :
    Continuous (fun p : (Circle × ℝ) × unitDisc => boundaryStrip p.1.1 p.1.2 p.2) := by
  have hc : Continuous (fun p : (Circle × ℝ) × unitDisc => boundaryCayley p.1.1 p.2) :=
    prop52_boundaryCayley_jointly_continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hx : Continuous (fun p : (Circle × ℝ) × unitDisc => (p.1.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  have hg : ContinuousAt (fun r : (Circle × ℝ) × unitDisc =>
      boundaryCayley r.1.1 r.2 - (r.1.2 : ℂ)) p := (hc.sub hx).continuousAt
  have hlog : ContinuousAt Complex.log (boundaryCayley p.1.1 p.2 - (p.1.2 : ℂ)) :=
    (analyticOnNhd_log_halfPlane _
      (boundaryCayley_sub_real_mem p.1.1 p.1.2 p.2.property)).continuousAt
  exact hlog.comp (f := fun r : (Circle × ℝ) × unitDisc => boundaryCayley r.1.1 r.2 - (r.1.2 : ℂ)) hg

/-- Joint continuity survives the paper's affine normalisation: origin0,
lower boundary height-1. Its denominator is strictly positive. -/
theorem prop52_normalized_boundaryStrip_jointly_continuous :
    Continuous (fun p : (Circle × ℝ) × unitDisc =>
      (boundaryStrip p.1.1 p.1.2 p.2 - boundaryStrip p.1.1 p.1.2 0) /
        ((boundaryStrip p.1.1 p.1.2 0).im : ℂ)) := by
  have hbase : Continuous (fun p : (Circle × ℝ) × unitDisc => boundaryStrip p.1.1 p.1.2 0) :=
    prop52_boundaryStrip_jointly_continuous.comp (f := fun p : (Circle × ℝ) × unitDisc => (p.1, discZero)) (continuous_fst.prodMk
      (continuous_const : Continuous (fun _ : (Circle × ℝ) × unitDisc => discZero)))
  apply (prop52_boundaryStrip_jointly_continuous.sub hbase).div
    (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hbase))
  intro p
  apply Complex.ofReal_ne_zero.mpr
  have hm := boundaryStrip_mapsTo p.1.1 p.1.2 (show (0 : ℂ) ∈ ball 0 1 by simp)
  exact ne_of_gt hm.1

/-- Convergence of the two finite parameters proves local uniform
convergence of the FULL normalised strip coordinates. -/
theorem prop52_normalized_strip_coordinates_tendsto
    {ι : Type*} {l : Filter ι} {a : ι → Circle} {b : Circle}
    {x : ι → ℝ} {y : ℝ} (ha : Tendsto a l (𝓝 b)) (hx : Tendsto x l (𝓝 y)) :
    TendstoLocallyUniformly
      (fun i (z : unitDisc) => (boundaryStrip (a i) (x i) z - boundaryStrip (a i) (x i) 0) /
        ((boundaryStrip (a i) (x i) 0).im : ℂ))
      (fun z : unitDisc => (boundaryStrip b y z - boundaryStrip b y 0) /
        ((boundaryStrip b y 0).im : ℂ)) l := by
  let C : C(Circle × ℝ, C(unitDisc, ℂ)) :=
    (⟨fun r : (Circle × ℝ) × unitDisc =>
      (boundaryStrip r.1.1 r.1.2 r.2 - boundaryStrip r.1.1 r.1.2 0) /
        ((boundaryStrip r.1.1 r.1.2 0).im : ℂ),
      prop52_normalized_boundaryStrip_jointly_continuous⟩ :
        C((Circle × ℝ) × unitDisc, ℂ)).curry
  have hC : Tendsto (fun i => C (a i, x i)) l (𝓝 (C (b, y))) :=
    C.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hx)
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hC
/-- The second endpoint gives the finite real Cayley centre, continuously
when the two limiting boundary endpoints are distinct. -/
theorem prop52_cayley_boundary_centres_tendsto
    {ι : Type*} {l : Filter ι} {a b : ι → Circle} {p q : Circle}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q)) (hpq : p ≠ q) :
    Tendsto (fun i => (boundaryCayley (a i) (b i : ℂ)).re) l
      (𝓝 (boundaryCayley p (q : ℂ)).re) := by
  have haC := continuous_subtype_val.continuousAt.tendsto.comp ha
  have hbC := continuous_subtype_val.continuousAt.tendsto.comp hb
  have hpne : (p : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hrot := (haC.inv₀ hpne).mul hbC
  have hden : 1 - (p : ℂ)⁻¹ * (q : ℂ) ≠ 0 := by
    intro h
    exact hpq (Subtype.ext ((boundaryCayley_denominator_eq_zero_iff p q).mp h).symm)
  have hformula : Tendsto (fun i => Complex.I * (1 + (a i : ℂ)⁻¹ * (b i : ℂ)) /
      (1 - (a i : ℂ)⁻¹ * (b i : ℂ))) l
      (𝓝 (Complex.I * (1 + (p : ℂ)⁻¹ * (q : ℂ)) / (1 - (p : ℂ)⁻¹ * (q : ℂ)))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add hrot)).div
      (tendsto_const_nhds.sub hrot) hden
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (show Tendsto (fun i => boundaryCayley (a i) (b i : ℂ)) l
      (𝓝 (boundaryCayley p (q : ℂ))) from hformula)

/-- The full normalized strip formula converges when its two boundary
endpoints converge to distinct limits. Its real centre is derived from
the second endpoint, rather than supplied as an independent limit. -/
theorem prop52_strip_coordinates_of_boundary_pairs_tendsto
    {ι : Type*} {l : Filter ι} {a b : ι → Circle} {p q : Circle}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q)) (hpq : p ≠ q) :
    TendstoLocallyUniformly
      (fun i (z : unitDisc) =>
        (boundaryStrip (a i) (boundaryCayley (a i) (b i : ℂ)).re z -
          boundaryStrip (a i) (boundaryCayley (a i) (b i : ℂ)).re 0) /
          ((boundaryStrip (a i) (boundaryCayley (a i) (b i : ℂ)).re 0).im : ℂ))
      (fun z : unitDisc =>
        (boundaryStrip p (boundaryCayley p (q : ℂ)).re z -
          boundaryStrip p (boundaryCayley p (q : ℂ)).re 0) /
          ((boundaryStrip p (boundaryCayley p (q : ℂ)).re 0).im : ℂ)) l :=
  prop52_normalized_strip_coordinates_tendsto ha
    (prop52_cayley_boundary_centres_tendsto ha hb hpq)

end MCWDClassification
