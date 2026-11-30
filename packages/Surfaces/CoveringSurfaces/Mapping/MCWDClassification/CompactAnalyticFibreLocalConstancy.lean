module
public import MCWDClassification.CompactAnalyticFibreLayers
public import Mathlib.Topology.LocallyConstant.Basic
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Away from the image of the actual source frontier, compactness excludes
additional preimages outside a constructed persistent fibre core. Thus the
FULL weighted analytic count, including critical orders, is locally constant. -/
theorem fibreMultiplicity_eventually_eq_off_compact_boundary {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z)
    (y : ℂ) (hy : y ∉ f '' frontier U) :
    ∀ᶠ w in 𝓝 y,fibreMultiplicity f U w = fibreMultiplicity f U y := by
  obtain ⟨S,hS,hSU,hcore,hstable⟩ := exists_persistent_open_fibre_core hU
    (hf.mono subset_closure) (finite_fibres_of_compact_analytic_closure hK hf hnc)
    (fun z hz => hnc z (subset_closure hz)) y
  have hbad : IsCompact (f '' (closure U \ S)) :=
    (hK.diff hS).image_of_continuousOn (hf.continuousOn.mono sdiff_subset)
  have hyn : y ∉ f '' (closure U \ S) := by
    rintro ⟨z,hz,hzy⟩
    have hzU : z ∈ U := by
      by_contra hn
      apply hy
      refine ⟨z,?_,hzy⟩
      rw [frontier,hU.interior_eq]
      exact ⟨hz.1,hn⟩
    exact hz.2 (hcore ⟨hzU,hzy⟩)
  filter_upwards [hstable,hbad.isClosed.isOpen_compl.mem_nhds hyn] with w hw hwb
  have heq : U ∩ f ⁻¹' {w} = S ∩ f ⁻¹' {w} := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨?_,hz.2⟩
      by_contra hzn
      exact hwb ⟨z,⟨subset_closure hz.1,hzn⟩,hz.2⟩
    · exact inter_subset_inter_left _ hSU
  exact (fibreMultiplicity_eq_of_fibre_eq w heq).trans hw

/-- Actual analytic weighted valence is locally constant on the complement
of the mapped source boundary, rather than merely almost everywhere. -/
theorem fibreMultiplicity_isLocallyConstant_off_compact_boundary {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) :
    IsLocallyConstant (fun y : ↥((f '' frontier U)ᶜ) => fibreMultiplicity f U y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  exact (continuous_subtype_val.tendsto y).eventually
    (fibreMultiplicity_eventually_eq_off_compact_boundary hU hK hf hnc y y.property)
end MCWDClassification

