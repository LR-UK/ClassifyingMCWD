module
public import MCWDClassification.ComponentFrontierExactGerm
public import MCWDClassification.AxisComplementFrontierCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Restrict a supplied ACTUAL global im-axis chart to its genuine germ;
the local re-axis coordinate retains its exact global formula I*e. -/
theorem exists_re_axis_restriction_of_global_im_germ
    {S : Set ℂ} {p : ℂ} (e : ℂ ≃ₜ ℂ) (he0 : e p = 0)
    (hgerm : ∀ᶠ w in 𝓝 p,w ∈ S ↔ (e w).im = 0) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,p ∈ q.source ∧ q p = 0 ∧
      (∀ w ∈ q.source,w ∈ S ↔ (q w).re = 0) ∧
      ∀ w,q w = Complex.I * e w := by
  obtain ⟨V,hVa,hV,hpV⟩ := mem_nhds_iff.mp hgerm
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := (OpenPartialHomeomorph.ofSet V hV).trans (e.trans R).toOpenPartialHomeomorph
  refine ⟨q,⟨hpV,mem_univ _⟩,?_,?_,fun _ => rfl⟩
  · change Complex.I * e p = 0
    rw [he0,mul_zero]
  · intro w hw
    change w ∈ S ↔ (Complex.I * e w).re = 0
    have hh : w ∈ S ↔ (e w).im = 0 := hVa hw.1
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] using hh
/-- Removing the local axis carrier preserves the SAME chosen global
metric chart as a germ of the actual complement frontier. -/
theorem global_im_axis_germ_frontier_complement
    {S : Set ℂ} {p : ℂ} (e : ℂ ≃ₜ ℂ) (he0 : e p = 0)
    (hgerm : ∀ᶠ w in 𝓝 p,w ∈ S ↔ (e w).im = 0) :
    ∀ᶠ w in 𝓝 p,w ∈ frontier Sᶜ ↔ (e w).im = 0 := by
  obtain ⟨q,hpq,_hq0,hqa,hqe⟩ := exists_re_axis_restriction_of_global_im_germ e he0 hgerm
  filter_upwards [q.open_source.mem_nhds hpq] with w hw
  have hh := axis_coordinate_frontier_complement q hqa w hw
  rw [hqe] at hh
  simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] using hh
/-- A frontier germ transfers to the ACTUAL component frontier while the
SAME global chart (and hence both its metric bounds) is retained. -/
theorem global_im_axis_germ_frontier_connectedComponentIn
    {F : Set ℂ} (hF : IsOpen F) (a : ℂ) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn F a))
    (e : ℂ ≃ₜ ℂ) (he0 : e p = 0)
    (hgerm : ∀ᶠ w in 𝓝 p,w ∈ frontier F ↔ (e w).im = 0) :
    ∀ᶠ w in 𝓝 p,w ∈ frontier (connectedComponentIn F a) ↔ (e w).im = 0 := by
  obtain ⟨q,hpq,hq0,hqa,_hqe⟩ := exists_re_axis_restriction_of_global_im_germ e he0 hgerm
  have hcomponent := frontier_connectedComponentIn_eventually_eq_of_axis hF a hp q hpq hq0 hqa
  filter_upwards [hcomponent,hgerm] with w hw hg
  exact hw.trans hg
end MCWDClassification
