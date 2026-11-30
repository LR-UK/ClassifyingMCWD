module
public import MCWDClassification.DiscRadialDistance
public import MCWDClassification.CoverLoopBounds
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Metric
open scoped unitInterval ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

private theorem radial_parameter_bounds (b : unitDisc) (t : I) :
    0 ≤ (t : ℝ) * ‖(b : ℂ)‖ ∧ (t : ℝ) * ‖(b : ℂ)‖ < 1 := by
  have hb : ‖(b : ℂ)‖ < 1 := by simpa only [unitDisc, TopologicalSpace.Opens.mem_mk, mem_ball_zero_iff] using b.property
  exact ⟨mul_nonneg t.property.1 (norm_nonneg _),
    (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hb⟩

/-- The radial arc from the centre to a point of the disc. -/
def discRadialPath (b : unitDisc) : Path discZero b where
  toFun t := ⟨(t : ℝ) * (b : ℂ), by
    simpa only [unitDisc, TopologicalSpace.Opens.mem_mk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.property.1] using (radial_parameter_bounds b t).2⟩
  continuous_toFun := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
  source' := by apply Subtype.ext; simp [discZero]
  target' := by apply Subtype.ext; simp

/-- Radial position, parametrised by the ordinary interval, is monotone in
hyperbolic length. -/
theorem discRadialCoordinate_monotone (b : unitDisc) :
    Monotone (fun t : I => discRadialCoordinate ((t : ℝ) * ‖(b : ℂ)‖)) := by
  intro s t hst
  have hs := radial_parameter_bounds b s
  have ht := radial_parameter_bounds b t
  have hd := disc_distance_real_eq_sub hs.1
    (mul_le_mul_of_nonneg_right hst (norm_nonneg _)) ht.2
  have hn := RiemannDynamics.hyperbolicDistDisk_nonneg
    (((s : ℝ) * ‖(b : ℂ)‖ : ℝ) : ℂ) (((t : ℝ) * ‖(b : ℂ)‖ : ℝ) : ℂ)
  linarith

/-- The radial arc realises distance from the origin: the geodesic length
identity used in the upper bound of Lemma 2.11. -/
theorem discRadialPath_length (b : unitDisc) :
    discPathLength (discRadialPath b) =
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ)) := by
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
  let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  let f : I → ℝ := fun t => discRadialCoordinate ((t : ℝ) * ‖(b : ℂ)‖)
  have heq : eVariationOn (discRadialPath b : I → unitDisc) univ = eVariationOn f univ := by
    apply variation_eq_of_pairwise_edist_eq
    intro s hs t ht
    rw [edist_dist, edist_dist]
    congr 1
    change RiemannDynamics.hyperbolicDistDisk ((s : ℝ) * (b : ℂ)) ((t : ℝ) * (b : ℂ)) = _
    rw [disc_distance_scalar_radius]
    exact disc_distance_real_eq_dist (radial_parameter_bounds b s).1
      (radial_parameter_bounds b s).2 (radial_parameter_bounds b t).1 (radial_parameter_bounds b t).2
  have hv := ((discRadialCoordinate_monotone b).monotoneOn univ).eVariationOn_eq
    (s := univ) (a := (0 : I)) (b := (1 : I)) (mem_univ _) (mem_univ _)
  have hu : univ ∩ Icc (0 : I) 1 = univ := by rw [← unitInterval.univ_eq_Icc, inter_self]
  rw [hu] at hv
  change eVariationOn (discRadialPath b : I → unitDisc) univ = _
  rw [heq, hv]
  congr 1
  have hd := disc_distance_scalar_radius (b : ℂ) 0 1
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul] at hd
  have hb : ‖(b : ℂ)‖ < 1 := by simpa only [unitDisc, TopologicalSpace.Opens.mem_mk, mem_ball_zero_iff] using b.property
  rw [hd]
  simpa using (disc_distance_real_eq_sub (s := 0) (by norm_num) (norm_nonneg (b : ℂ)) hb).symm

end MCWDClassification



