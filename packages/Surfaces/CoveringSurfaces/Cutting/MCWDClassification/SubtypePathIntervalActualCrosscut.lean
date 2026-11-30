module
public import MCWDClassification.AnalyticSphericalUnitPath
public import MCWDClassification.AhlforsActualRelativeCurves
@[expose] public section
noncomputable section
open Set Function
open scoped unitInterval
namespace MCWDClassification

/-- Normalize a literal interval of the ORIGINAL injective subtype path to
an actual boundary-to-boundary crosscut. The exact affine trace and open
carrier are retained, so its original metric variation is unchanged. -/
theorem subtype_path_interval_actual_crosscut
    {C Ω : Set ℂ} (hΩ : IsOpen Ω) (hC : C ⊆ closure Ω)
    {x y : C} (q : Path x y) (hqi : Injective q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hpa : (q.extend a : ℂ) ∉ Ω) (hpb : (q.extend b : ℂ) ∉ Ω)
    (hinside : ∀ t ∈ Ioo a b,(q.extend t : ℂ) ∈ Ω) :
    ∃ c : ActualRelativeCurve Ω,
      (∀ t : I,c.trace t = (q.extend (a+(b-a)*(t : ℝ)) : ℂ)) ∧
      c.relativeCarrier = (fun t => (q.extend t : ℂ)) '' Ioo a b ∧
      Injective c.trace ∧
      range c.trace = (fun t => (q.extend t : ℂ)) '' Icc a b ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (c.trace t : OnePoint ℂ)) univ =
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q.extend t : OnePoint ℂ)) (Icc a b) := by
  have hi : InjOn (fun t => (q.extend t : ℂ)) (Icc a b) := by
    intro s hs t ht heq
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1,hs.2.trans hb⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
    have heq' : q.extend s = q.extend t := Subtype.val_injective heq
    rw [q.extend_apply hs',q.extend_apply ht'] at heq'
    exact congrArg Subtype.val (hqi heq')
  obtain ⟨γ,hγ,hinj,hrange,hopen⟩ := embedded_interval_unit_path
    (fun t => (q.extend t : ℂ)) hab
    (continuous_subtype_val.comp q.continuous_extend).continuousOn hi
  have hp : (q.extend a : ℂ) ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hC (q.extend a).property,hpa⟩
  have hq : (q.extend b : ℂ) ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hC (q.extend b).property,hpb⟩
  have hγin : ∀ t : I,t ≠ 0 → t ≠ 1 → γ t ∈ Ω := by
    intro t ht0 ht1
    have ht : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
      lt_of_le_of_ne t.property.2 ht1⟩
    obtain ⟨s,hs,heq⟩ := hopen ▸ (show γ t ∈ γ '' Ioo (0 : I) 1 from ⟨t,ht,rfl⟩)
    exact heq ▸ hinside s hs
  let c : ActualRelativeCurve Ω := .crosscut γ hp hq hinj hγin
  refine ⟨c,hγ,hopen,hinj,hrange,?_⟩
  change eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ = _
  simp_rw [hγ]
  exact affine_unit_interval_eVariationOn_eq
    (fun t => NoWanderingDomains.stereoEmbed (q.extend t : OnePoint ℂ)) hab
end MCWDClassification
