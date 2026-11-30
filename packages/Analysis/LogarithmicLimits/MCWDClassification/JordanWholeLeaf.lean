module
public import MCWDClassification.LeafSubtypeRealCharts

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A Jordan subcurve of a connected leaf with ambient real-slice charts
is the entire leaf. -/
theorem jordan_subcurve_eq_leaf_of_real_slice_charts
    {X : Type*} [TopologicalSpace X] [T2Space X] {J L : Set X}
    (hJ : TauCeti.IsJordanCurve J) (hJL : J ⊆ L) (hL : IsPreconnected L)
    (hcharts : ∀ p ∈ L, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∃ W : Set ℝ, IsOpen W ∧ Nonempty (↥(L ∩ V) ≃ₜ W)) :
    J = L := by
  let K : Set L := Subtype.val ⁻¹' J
  have himage : Subtype.val '' K = J :=
    image_preimage_eq_of_subset (by simpa using hJL)
  have hKc : IsCompact K := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rw [himage]; exact hJ.isCompact)
  have hK : TauCeti.IsJordanCurve K :=
    TauCeti.IsJordanCurve.of_image hKc continuous_subtype_val.continuousOn
      Subtype.val_injective.injOn (by rw [himage]; exact hJ)
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  have hKu : K = univ := jordan_curve_eq_univ_of_real_charts hK (by
    intro p _
    obtain ⟨V, hV, hpV, W, hW, ⟨h⟩⟩ := hcharts p.val p.property
    exact real_chart_on_subtype_of_slice_homeomorph hV hW h p hpV)
  rw [← himage, hKu]
  simpa only [image_univ] using (Subtype.range_coe (s := L))

end MCWDClassification

