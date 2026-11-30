module
public import MCWDClassification.CoveringSections
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Descend a covering through a continuous surjection when the descended
map is a local homeomorphism and the base is locally connected. Uniform
inverse sections come from the covering composite; uniqueness identifies
those with the same value over the centre. -/
theorem covering_of_covering_composite {D E X : Type*}
    [TopologicalSpace D] [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : D → E} {f : E → X} (hp : Continuous p) (hps : Surjective p)
    (hf : IsLocalHomeomorph f) (hfs : Surjective f)
    (hq : IsCoveringMap (f ∘ p)) : IsCoveringMap f := by
  intro y
  obtain ⟨_, U, hyU, hU, _, H, hH⟩ := hq y
  let V := connectedComponentIn U y
  have hVU : V ⊆ U := connectedComponentIn_subset U y
  have hyV : y ∈ V := mem_connectedComponentIn hyU
  have hV : IsOpen V := hU.connectedComponentIn
  have hcV : IsPreconnected V := isPreconnected_connectedComponentIn
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hcV
  let : Nonempty (f ⁻¹' {y}) := by
    obtain ⟨e, he⟩ := hfs y
    exact ⟨⟨e, he⟩⟩
  let raw (i : (f ∘ p) ⁻¹' {y}) (v : V) : E :=
    p (H.symm (⟨v, hVU v.property⟩, i))
  have hraw_cont (i : (f ∘ p) ⁻¹' {y}) : Continuous (raw i) := by
    exact hp.comp (continuous_subtype_val.comp
      (H.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)))
  have hraw_section (i : (f ∘ p) ⁻¹' {y}) (v : V) : f (raw i v) = v := by
    have hh := hH (H.symm (⟨v, hVU v.property⟩, i))
    simpa only [H.apply_symm_apply, comp_apply, raw] using hh.symm
  have hraw_inv (a : D) (ha : f (p a) ∈ V) :
      raw (H ⟨a, hVU ha⟩).2 ⟨f (p a), ha⟩ = p a := by
    have he : H.symm (⟨f (p a), hVU ha⟩, (H ⟨a, hVU ha⟩).2) = ⟨a, hVU ha⟩ := by
      apply H.injective
      rw [H.apply_symm_apply]
      exact Prod.ext (Subtype.ext (hH ⟨a, hVU ha⟩).symm) rfl
    exact congrArg (fun b => p b.val) he
  choose lift hlift using fun i : f ⁻¹' {y} => hps i.val
  have hliftV (i : f ⁻¹' {y}) : f (p (lift i)) ∈ V := by
    rw [hlift i, i.property]
    exact hyV
  let index (i : f ⁻¹' {y}) := (H ⟨lift i, hVU (hliftV i)⟩).2
  let s (i : f ⁻¹' {y}) := raw (index i)
  have hsbase (i : f ⁻¹' {y}) : s i ⟨y, hyV⟩ = i := by
    have he := hraw_inv (lift i) (hliftV i)
    change raw (index i) ⟨y, hyV⟩ = i
    have hv : (⟨f (p (lift i)), hliftV i⟩ : V) = ⟨y, hyV⟩ :=
      Subtype.ext ((congrArg f (hlift i)).trans i.property)
    change raw (index i) ⟨f (p (lift i)), hliftV i⟩ = p (lift i) at he
    rw [hv] at he
    exact he.trans (hlift i)
  apply evenlyCovered_of_sections hf hV hyV hcV s (fun i => hraw_cont (index i))
    (fun i v => hraw_section (index i) v) hsbase
  intro e he
  obtain ⟨a, ha⟩ := hps e
  have hav : f (p a) ∈ V := ha.symm ▸ he
  let j := (H ⟨a, hVU hav⟩).2
  let i : f ⁻¹' {y} := ⟨raw j ⟨y, hyV⟩, hraw_section j ⟨y, hyV⟩⟩
  have heq : s i = raw j := (T2Space.isSeparatedMap f).eq_of_comp_eq
    hf.isLocallyInjective (hraw_cont (index i)) (hraw_cont j)
    (funext fun v => (hraw_section (index i) v).trans (hraw_section j v).symm)
    ⟨y, hyV⟩ (hsbase i)
  refine ⟨i, ⟨f (p a), hav⟩, ?_⟩
  rw [heq]
  exact (hraw_inv a hav).trans ha

end MCWDClassification
