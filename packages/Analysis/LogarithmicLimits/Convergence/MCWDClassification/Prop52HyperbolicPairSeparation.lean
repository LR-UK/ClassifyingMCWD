module
public import MCWDClassification.Prop52BoundaryPairPowerData

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The fixed-pair Vieta identity passes to simultaneous limits of the
automorphisms and their two boundary parameters. -/
theorem prop52_boundary_pair_sum_passes_to_limit
    {e : ℕ → DiscAut} {f : DiscAut} {a b : ℕ → ClosedDisc} {x y : ClosedDisc}
    (he : Tendsto e atTop (𝓝 f)) (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 y))
    (hs : ∀ n, conj ((e n).val.symm discZero : ℂ) *
      ((a n : ℂ) + (b n : ℂ)) + ((discAutCircle (e n) : ℂ) - 1) = 0) :
    conj (f.val.symm discZero : ℂ) * ((x : ℂ) + (y : ℂ)) +
      ((discAutCircle f : ℂ) - 1) = 0 := by
  have hc := ((continuous_subtype_val.comp continuous_discAut_center).continuousAt.tendsto).comp he
  have hu := ((continuous_subtype_val.comp continuous_discAutCircle).continuousAt.tendsto).comp he
  have hxa := continuous_subtype_val.continuousAt.tendsto.comp ha
  have hxb := continuous_subtype_val.continuousAt.tendsto.comp hb
  have hsum : Tendsto (fun n => conj ((e n).val.symm discZero : ℂ) *
      ((a n : ℂ) + (b n : ℂ)) + ((discAutCircle (e n) : ℂ) - 1)) atTop
      (𝓝 (conj (f.val.symm discZero : ℂ) * ((x : ℂ) + (y : ℂ)) +
        ((discAutCircle f : ℂ) - 1))) :=
    ((Complex.continuous_conj.continuousAt.tendsto.comp hc).mul (hxa.add hxb)).add
      (hu.sub tendsto_const_nhds)
  have hzero : Tendsto (fun n => conj ((e n).val.symm discZero : ℂ) *
      ((a n : ℂ) + (b n : ℂ)) + ((discAutCircle (e n) : ℂ) - 1)) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hs n).symm))
  exact tendsto_nhds_unique hsum hzero

/-- A full pair with the limiting Vieta identity cannot collapse at a
free automorphism with two distinct boundary fixed points. -/
theorem prop52_hyperbolic_boundary_pair_distinct_of_sum
    (e : DiscAut) (hf : ∀ z : unitDisc, e.val z ≠ z)
    (x y : ClosedDisc) (hxy : x ≠ y)
    (hx : x ∈ discBoundaryFixedPoints e) (hy : y ∈ discBoundaryFixedPoints e)
    (a b : ClosedDisc) (ha : a ∈ discBoundaryFixedPoints e)
    (hs : conj (e.val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
      ((discAutCircle e : ℂ) - 1) = 0) : a ≠ b := by
  have hA : conj (e.val.symm discZero : ℂ) ≠ 0 := by
    intro h
    exact prop52_free_discAut_center_ne_zero e hf (by simpa using congrArg conj h)
  have hsumxy := prop52_distinct_boundary_fixed_pair_sum e x y hxy hx hy
  have hsumval : (a : ℂ) + (b : ℂ) = (x : ℂ) + (y : ℂ) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show conj (e.val.symm discZero : ℂ) *
      (((a : ℂ) + (b : ℂ)) - ((x : ℂ) + (y : ℂ))) = 0 from ?_)).resolve_left hA
    linear_combination hs - hsumxy
  intro hab
  subst b
  have hne : e ≠ 1 := by intro h; subst e; exact hf discZero rfl
  rcases discBoundaryFixedPoints_no_three_distinct e hne x y a hx hy ha with h | h | h
  · exact hxy h
  · subst a
    exact hxy (Subtype.ext (by linear_combination hsumval))
  · subst a
    exact hxy (Subtype.ext (by linear_combination -hsumval))

end MCWDClassification
