module
public import MCWDClassification.AnalyticSphericalUnitPath
@[expose] public section
noncomputable section
open Set Function
open scoped unitInterval
namespace MCWDClassification

/-- Literal constant extension of a path preserves the ORIGINAL whole
unit-interval metric variation, for any metric observation. -/
theorem path_extend_unit_metric_variation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    {x y : X} (q : Path x y) (F : X → Y) :
    eVariationOn (fun t : I => F (q t)) univ =
      eVariationOn (fun t : ℝ => F (q.extend t)) (Icc 0 1) := by
  have h := affine_unit_interval_eVariationOn_eq (fun t => F (q.extend t))
    (show (0 : ℝ) < 1 from zero_lt_one)
  convert h using 1
  congr 1
  funext t
  simp only [sub_zero,one_mul,zero_add,q.extend_extends']

/-- Concatenation charges each ORIGINAL path exactly once. This is an
extended-real equality, so no finiteness or continuity of the observation
is required. It applies in particular to the retained Jordan q.trans r. -/
theorem path_trans_metric_variation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    {x y z : X} (q : Path x y) (r : Path y z) (F : X → Y) :
    eVariationOn (fun t : I => F ((q.trans r) t)) univ =
      eVariationOn (fun t : I => F (q t)) univ +
        eVariationOn (fun t : I => F (r t)) univ := by
  have hleft := affine_unit_interval_eVariationOn_eq
    (fun t => F ((q.trans r).extend t)) (show (0 : ℝ) < 1/2 by norm_num)
  have hright := affine_unit_interval_eVariationOn_eq
    (fun t => F ((q.trans r).extend t)) (show (1/2 : ℝ) < 1 by norm_num)
  have heqleft : (fun t : I => F ((q.trans r).extend (0+(1/2-0)*(t : ℝ)))) =
      (fun t : I => F (q t)) := by
    funext t
    rw [q.extend_trans_of_le_half r (by have := t.property.2; linarith)]
    have he : 2*(0+(1/2-0)*(t : ℝ)) = t := by ring
    rw [he,q.extend_extends']
  have heqright : (fun t : I => F ((q.trans r).extend (1/2+(1-1/2)*(t : ℝ)))) =
      (fun t : I => F (r t)) := by
    funext t
    rw [q.extend_trans_of_half_le r (by have := t.property.1; linarith)]
    have he : 2*(1/2+(1-1/2)*(t : ℝ))-1 = t := by ring
    rw [he,r.extend_extends']
  rw [heqleft] at hleft
  rw [heqright] at hright
  have hs := eVariationOn.Icc_add_Icc (fun t : ℝ => F ((q.trans r).extend t))
    (s := univ) (a := 0) (b := 1/2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at hs
  rw [path_extend_unit_metric_variation (q.trans r) F,← hs,← hleft,← hright]
end MCWDClassification
