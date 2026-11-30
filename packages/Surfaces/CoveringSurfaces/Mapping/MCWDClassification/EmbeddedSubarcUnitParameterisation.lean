module
public import MCWDClassification.RealChartSubarcGeometry

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Affine reparametrisation of an ACTUAL embedded interval preserves its
closed carrier, open-interval image, endpoints, and injectivity exactly. -/
theorem embedded_interval_unit_parameterisation
    {K : Type*} [TopologicalSpace K] (γ : ℝ → K) (p q : ℝ) (hpq : p < q)
    (hc : ContinuousOn γ (Icc p q)) (hi : InjOn γ (Icc p q)) :
    let δ : ℝ → K := fun t => γ (p+(q-p)*t)
    ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      δ 0 = γ p ∧ δ 1 = γ q ∧
      δ '' Icc 0 1 = γ '' Icc p q ∧ δ '' Ioo 0 1 = γ '' Ioo p q := by
  let L : ℝ → ℝ := fun t => p+(q-p)*t
  have hLc : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hLm : StrictMono L := by
    intro x y h
    simpa only [L,add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left h (sub_pos.mpr hpq)) p
  have hL0 : L 0 = p := by simp only [L,mul_zero,add_zero]
  have hL1 : L 1 = q := by dsimp [L]; ring
  have hLI : L '' Icc 0 1 = Icc p q := by
    simpa only [hL0,hL1] using hLc.image_Icc_of_strictMono hLm (a:=0) (b:=1)
  have hLO : L '' Ioo 0 1 = Ioo p q := by
    simpa only [hL0,hL1] using hLc.image_Ioo_of_strictMono hLm (a:=0) (b:=1)
  have hmaps : MapsTo L (Icc 0 1) (Icc p q) := by rw [mapsTo_iff_image_subset,hLI]
  refine ⟨hc.comp hLc.continuousOn hmaps,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hLm.injective (hi (hmaps hx) (hmaps hy) hxy)
  · exact congrArg γ hL0
  · exact congrArg γ hL1
  · change (γ ∘ L) '' Icc 0 1 = γ '' Icc p q
    rw [image_comp,hLI]
  · change (γ ∘ L) '' Ioo 0 1 = γ '' Ioo p q
    rw [image_comp,hLO]
end MCWDClassification