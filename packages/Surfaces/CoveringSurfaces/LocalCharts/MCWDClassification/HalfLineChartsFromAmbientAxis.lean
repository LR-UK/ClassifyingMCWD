module
public import MCWDClassification.ClosedHalfSpaceCharts
public import Mathlib.Tactic
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Topology NNReal
namespace MCWDClassification

/-- An actual ambient negative-half-axis coordinate gives a half-LINE chart
on the SAME carrier subtype, centred at its endpoint. No half-line chart or
one-manifold classification is assumed as a source conclusion. -/
theorem halfline_chart_on_subtype_of_half_axis_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (p : S) (hp : p.val ∈ e.source) (he0 : e p = 0)
    (haxis : ∀ x ∈ e.source,x ∈ S ↔ (e x).re = 0 ∧ (e x).im ≤ 0) :
    ∃ c : OpenPartialHomeomorph S NNReal,p ∈ c.source ∧ c p = 0 := by
  let W : Set S := {z | (z : X) ∈ e.source}
  let A : NNReal → ℂ := fun t => ⟨0,-(t : ℝ)⟩
  have hAc : Continuous A := by
    change Continuous (fun t : NNReal => (⟨(0 : ℝ),-(t : ℝ)⟩ : ℂ))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_subtype_val.neg)
  let T : Set NNReal := {t | A t ∈ e.target}
  have hWo : IsOpen W := e.open_source.preimage continuous_subtype_val
  have hTo : IsOpen T := e.open_target.preimage hAc
  let coord : W → NNReal := fun z => ⟨-(e z.val.val).im,by
    have hh := (haxis _ z.property).mp z.val.property
    linarith⟩
  have hcoord (z : W) : A (coord z) = e z.val.val := by
    have hh := (haxis _ z.property).mp z.val.property
    apply Complex.ext
    · exact hh.1.symm
    · change -(-(e z.val.val).im) = (e z.val.val).im
      ring
  have hInvS (t : T) : e.symm (A t.val) ∈ S := by
    apply (haxis _ (e.map_target t.property)).mpr
    rw [e.right_inv t.property]
    exact ⟨rfl,neg_nonpos.mpr t.val.property⟩
  let H : W ≃ₜ T := {
    toFun := fun z => ⟨coord z,by change A (coord z) ∈ e.target;rw [hcoord];exact e.map_source z.property⟩
    invFun := fun t => ⟨⟨e.symm (A t.val),hInvS t⟩,e.map_target t.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change e.symm (A (coord z)) = z.val.val
      rw [hcoord,e.left_inv z.property]
    right_inv := by
      intro t
      apply Subtype.ext
      apply Subtype.ext
      change -(e (e.symm (A t.val))).im = (t.val : ℝ)
      rw [e.right_inv t.property]
      change -(-(t.val : ℝ)) = (t.val : ℝ)
      ring
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (Complex.continuous_im.comp (e.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property))).neg
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact e.continuousOn_symm.comp_continuous
        (hAc.comp continuous_subtype_val) (fun t => t.property) }
  obtain ⟨c,hpc,hc⟩ := exists_partial_chart_of_open_region_homeomorph hWo hTo H (show p ∈ W from hp)
  refine ⟨c,hpc,?_⟩
  rw [hc ⟨p,hp⟩]
  apply Subtype.ext
  change -(e p).im = 0
  rw [he0,Complex.zero_im,neg_zero]
end MCWDClassification
