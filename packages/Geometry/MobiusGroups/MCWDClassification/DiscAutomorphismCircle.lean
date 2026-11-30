module
public import MCWDClassification.DiscAutomorphismParameters

@[expose] public section
open Set Function Metric Topology
open scoped Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The unique circle factor supplied by the existing standard-form theorem. -/
def discAutCircle (e : DiscAut) : Circle := (discAut_standard_form e).choose

theorem discAutCircle_spec (e : DiscAut) (z : unitDisc) :
    (e.val z : ℂ) = (discAutCircle e : ℂ) *
      (((z : ℂ) - (e.val.symm discZero : ℂ)) /
        (1 - conj (e.val.symm discZero : ℂ) * (z : ℂ))) :=
  (discAut_standard_form e).choose_spec z

def discHalf : unitDisc := ⟨(1 : ℂ) / 2, by
  change (1 : ℂ) / 2 ∈ ball (0 : ℂ) 1
  norm_num [mem_ball_zero_iff, norm_div]⟩

theorem discAut_inverse_half_ne_center (e : DiscAut) :
    (e.val.symm discHalf : ℂ) - (e.val.symm discZero : ℂ) ≠ 0 := by
  intro h
  have he : e.val.symm discHalf = e.val.symm discZero := Subtype.ext (sub_eq_zero.mp h)
  have hq := e.val.symm.injective he
  have hval := congrArg (fun z : unitDisc => (z : ℂ)) hq
  norm_num [discHalf, discZero] at hval

/-- Recover the circle factor using two continuously varying inverse images.
The nonzero target value avoids a choice of local evaluation point. -/
theorem discAutCircle_formula (e : DiscAut) :
    (discAutCircle e : ℂ) = ((1 : ℂ) / 2) *
      (1 - conj (e.val.symm discZero : ℂ) * (e.val.symm discHalf : ℂ)) /
      ((e.val.symm discHalf : ℂ) - (e.val.symm discZero : ℂ)) := by
  have h := discAutCircle_spec e (e.val.symm discHalf)
  simp only [Homeomorph.apply_symm_apply] at h
  have hD : 1 - conj (e.val.symm discZero : ℂ) * (e.val.symm discHalf : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_lt_one
      (mem_ball_zero_iff.mp (e.val.symm discHalf).property)
      (mem_ball_zero_iff.mp (e.val.symm discZero).property)
  apply (eq_div_iff (discAut_inverse_half_ne_center e)).mpr
  have hh := (div_eq_iff hD).mp (show
      (discAutCircle e : ℂ) *
          ((e.val.symm discHalf : ℂ) - (e.val.symm discZero : ℂ)) /
        (1 - conj (e.val.symm discZero : ℂ) * (e.val.symm discHalf : ℂ)) =
          (1 : ℂ) / 2 by
    simpa only [mul_div_assoc, discHalf] using h.symm)
  exact hh

/-- The circle factor is continuous in the auxiliary compact-open topology. -/
theorem continuous_discAutCircle : Continuous discAutCircle := by
  apply continuous_induced_rng.mpr
  change Continuous (fun e : DiscAut => (discAutCircle e : ℂ))
  have ha : Continuous (fun e : DiscAut => (e.val.symm discZero : ℂ)) :=
    continuous_subtype_val.comp continuous_discAut_center
  have hb : Continuous (fun e : DiscAut => (e.val.symm discHalf : ℂ)) :=
    continuous_subtype_val.comp
      ((show Continuous (fun f : C(unitDisc, unitDisc) => f discHalf) from
        continuous_eval_const discHalf).comp continuous_discAut_inverse)
  have hc := ((continuous_const (y := (1 : ℂ) / 2)).mul ((continuous_const (y := (1 : ℂ))).sub (Complex.continuous_conj.comp ha |>.mul hb))).div
    (hb.sub ha) discAut_inverse_half_ne_center
  exact hc.congr (fun e => (discAutCircle_formula e).symm)

end MCWDClassification




