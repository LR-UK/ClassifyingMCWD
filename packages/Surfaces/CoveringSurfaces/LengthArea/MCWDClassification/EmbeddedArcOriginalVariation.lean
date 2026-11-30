module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- A genuine embedded subarc of an ORIGINAL embedded compact interval
has a derived continuous, injective, monotone-or-antitone original parameter.
Metric variation is retained exactly on its original parameter image, and
is bounded by the original whole-arc variation. No parameter matching,
orientation or length inequality is supplied as a premise. -/
theorem embedded_subarc_original_parameter_variation
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [PseudoEMetricSpace Y]
    (γ δ : ℝ → X) (F : X → Y) {a b u v : ℝ} (huv : u ≤ v)
    (hγc : ContinuousOn γ (Icc a b)) (hγi : InjOn γ (Icc a b))
    (hδc : ContinuousOn δ (Icc u v)) (hδi : InjOn δ (Icc u v))
    (hsub : δ '' Icc u v ⊆ γ '' Icc a b) :
    ∃ φ : ℝ → ℝ,ContinuousOn φ (Icc u v) ∧ InjOn φ (Icc u v) ∧
      MapsTo φ (Icc u v) (Icc a b) ∧
      (∀ t ∈ Icc u v,δ t = γ (φ t)) ∧
      (StrictMonoOn φ (Icc u v) ∨ StrictAntiOn φ (Icc u v)) ∧
      eVariationOn (F ∘ δ) (Icc u v) = eVariationOn (F ∘ γ) (φ '' Icc u v) ∧
      eVariationOn (F ∘ δ) (Icc u v) ≤ eVariationOn (F ∘ γ) (Icc a b) := by
  classical
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : (Icc a b) ≃ₜ γ '' Icc a b :=
    Continuous.homeoOfEquivCompactToT2 (f := hγi.bijOn_image.equiv γ)
      (hγc.mapsToRestrict hγi.bijOn_image.mapsTo)
  let φ : ℝ → ℝ := fun t => if ht : t ∈ Icc u v then
    (H.symm ⟨δ t,hsub ⟨t,ht,rfl⟩⟩ : ℝ) else a
  have hφ (t : ℝ) (ht : t ∈ Icc u v) :
      φ t = (H.symm ⟨δ t,hsub ⟨t,ht,rfl⟩⟩ : ℝ) := dite_eq_left ht
  have hφmap : MapsTo φ (Icc u v) (Icc a b) := by
    intro t ht
    rw [hφ t ht]
    exact (H.symm ⟨δ t,hsub ⟨t,ht,rfl⟩⟩).property
  have hmatch (t : ℝ) (ht : t ∈ Icc u v) : δ t = γ (φ t) := by
    rw [hφ t ht]
    exact (congrArg Subtype.val (H.apply_symm_apply ⟨δ t,hsub ⟨t,ht,rfl⟩⟩)).symm
  have hφi : InjOn φ (Icc u v) := by
    intro s hs t ht heq
    exact hδi hs ht ((hmatch s hs).trans ((congrArg γ heq).trans (hmatch t ht).symm))
  have hDc : Continuous (fun t : Icc u v => (⟨δ t,hsub ⟨t,t.property,rfl⟩⟩ : γ '' Icc a b)) :=
    (continuousOn_iff_continuous_domRestrict.mp hδc).subtype_mk _
  have hφc : ContinuousOn φ (Icc u v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (H.symm.continuous.comp hDc)
    convert hc using 1
    funext t
    exact hφ t t.property
  have hm := hφc.strictMonoOn_of_injOn_Icc' huv hφi
  have heq : EqOn (F ∘ δ) ((F ∘ γ) ∘ φ) (Icc u v) := by
    intro t ht
    exact congrArg F (hmatch t ht)
  have hv : eVariationOn (F ∘ δ) (Icc u v) = eVariationOn (F ∘ γ) (φ '' Icc u v) := by
    rw [eVariationOn.eq_of_eqOn heq]
    rcases hm with hm | hm
    · exact eVariationOn.comp_eq_of_monotoneOn (F ∘ γ) φ hm.monotoneOn
    · exact eVariationOn.comp_eq_of_antitoneOn (F ∘ γ) φ hm.antitoneOn
  refine ⟨φ,hφc,hφi,hφmap,hmatch,hm,hv,?_⟩
  rw [hv]
  exact eVariationOn.mono _ (image_subset_iff.mpr hφmap)
end MCWDClassification
