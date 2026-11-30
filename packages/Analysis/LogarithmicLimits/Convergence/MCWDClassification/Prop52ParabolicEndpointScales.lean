module
public import MCWDClassification.Prop52ParabolicNormalizedLogLimit
public import MCWDClassification.Prop52TwoEndpointStripAction

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Boundary-pair Cayley coordinates in the symmetric endpoint formula. -/
theorem prop52_boundary_cayley_pair_formula (a b : Circle) :
    boundaryCayley a (b : ℂ) = Complex.I * ((a : ℂ) + (b : ℂ)) / ((a : ℂ) - (b : ℂ)) := by
  have ha : (a : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  by_cases hab : a = b
  · subst b
    simp [boundaryCayley, RiemannDynamics.cayleyToHalfPlane, ha]
  · have hdiff : (a : ℂ) - (b : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
    have hden : 1 - (a : ℂ)⁻¹ * (b : ℂ) ≠ 0 := by
      intro h
      exact hab (Subtype.ext ((boundaryCayley_denominator_eq_zero_iff a b).mp h).symm)
    unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane
    field_simp [ha, hdiff, hden]

/-- Swapping the two endpoints reverses the real Cayley centre. -/
theorem prop52_boundary_cayley_pair_swap (a b : Circle) :
    boundaryCayley b (a : ℂ) = -boundaryCayley a (b : ℂ) := by
  rw [prop52_boundary_cayley_pair_formula, prop52_boundary_cayley_pair_formula,
    show (b : ℂ) - (a : ℂ) = -((a : ℂ) - (b : ℂ)) by ring, div_neg]
  congr 1
  rw [add_comm (b : ℂ) (a : ℂ)]

/-- The reciprocal coalescence scale has a nonsingular formula at coincident
endpoints, including the parabolic finite stages. -/
theorem prop52_negative_inverse_cayley_pair_formula (a b : Circle) :
    -(boundaryCayley a (b : ℂ))⁻¹ =
      Complex.I * ((a : ℂ) - (b : ℂ)) / ((a : ℂ) + (b : ℂ)) := by
  rw [prop52_boundary_cayley_pair_formula]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, Complex.inv_I]
  ring

/-- Coalescing actual boundary endpoints force their reciprocal scale
to0, with no separate divergence-of-centres hypothesis. -/
theorem prop52_negative_inverse_cayley_pair_tendsto_zero
    {ι : Type*} {l : Filter ι} {a b : ι → Circle} {p : Circle}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p)) :
    Tendsto (fun i => -(boundaryCayley (a i) (b i : ℂ))⁻¹) l (𝓝 (0 : ℂ)) := by
  have haC := continuous_subtype_val.continuousAt.tendsto.comp ha
  have hbC := continuous_subtype_val.continuousAt.tendsto.comp hb
  have hp : (p : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hden : (p : ℂ) + (p : ℂ) ≠ 0 := by
    simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hp
  have h : Tendsto (fun i => Complex.I * ((a i : ℂ) - (b i : ℂ)) /
      ((a i : ℂ) + (b i : ℂ))) l (𝓝 (0 : ℂ)) := by
    have htmp := (tendsto_const_nhds (x := Complex.I)).mul (haC.sub hbC) |>.div (haC.add hbC) hden
    change Tendsto (fun i => Complex.I * ((a i : ℂ) - (b i : ℂ)) /
      ((a i : ℂ) + (b i : ℂ))) l
      (𝓝 (Complex.I * ((p : ℂ) - (p : ℂ)) / ((p : ℂ) + (p : ℂ)))) at htmp
    simpa only [sub_self, mul_zero, zero_div] using htmp
  simpa only [prop52_negative_inverse_cayley_pair_formula] using h

/-- The nonpositive-centre orientation gives a nonnegative real scale,
including scale0 at a parabolic finite stage; it tends to0 under actual
endpoint coalescence. -/
theorem prop52_nonnegative_coalescence_scales
    {ι : Type*} {l : Filter ι} {a b : ι → Circle} {p : Circle}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (hcentre : ∀ i, (boundaryCayley (a i) (b i : ℂ)).re ≤ 0) :
    (∀ i, 0 ≤ -((boundaryCayley (a i) (b i : ℂ)).re)⁻¹) ∧
      Tendsto (fun i => -((boundaryCayley (a i) (b i : ℂ)).re)⁻¹) l (𝓝 (0 : ℝ)) := by
  refine ⟨fun i => neg_nonneg.mpr (inv_nonpos.mpr (hcentre i)), ?_⟩
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (prop52_negative_inverse_cayley_pair_tendsto_zero ha hb)
  have heq (i : ι) : (-(boundaryCayley (a i) (b i : ℂ))⁻¹).re =
      -((boundaryCayley (a i) (b i : ℂ)).re)⁻¹ := by
    have hr : boundaryCayley (a i) (b i : ℂ) =
        ((boundaryCayley (a i) (b i : ℂ)).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im, prop52_boundaryCayley_boundary_im_zero]
    rw [hr]
    simp
  simpa only [Function.comp_def, heq, Complex.zero_re] using h

end MCWDClassification
