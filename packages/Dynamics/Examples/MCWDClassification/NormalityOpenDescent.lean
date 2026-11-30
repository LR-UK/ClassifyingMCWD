module
public import ComplexDynamics.Normality
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

@[expose] public section
open Set Function Filter
open scoped Topology Uniformity
noncomputable section
namespace MCWDClassification

/-- Locally uniform convergence descends through an open surjection.
The limit is proved constant on fibres by uniqueness of pointwise limits. -/
theorem exists_locallyUniform_limit_of_open_surjection
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [UniformSpace Z] [T2Space Z] (p : X → Y)
    (hp : IsOpenMap p) (hs : Surjective p)
    (F : ℕ → Y → Z) (g : X → Z)
    (h : TendstoLocallyUniformly (fun n x => F n (p x)) g atTop) :
    ∃ l : Y → Z, (∀ x, l (p x) = g x) ∧ TendstoLocallyUniformly F l atTop := by
  let s : Y → X := fun y => Classical.choose (hs y)
  have hps : ∀ y, p (s y) = y := fun y => Classical.choose_spec (hs y)
  let l : Y → Z := g ∘ s
  have heq : ∀ x, l (p x) = g x := by
    intro x
    have h₁ := h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (s (p x)))
    have h₂ := h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
    simp only [hps] at h₁
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨l, heq, ?_⟩
  intro V hV y
  obtain ⟨t, ht, hF⟩ := h V hV (s y)
  refine ⟨p '' t, ?_, ?_⟩
  · simpa only [hps] using hp.image_mem_nhds ht
  · filter_upwards [hF] with n hn
    rintro w ⟨x, hx, rfl⟩
    simpa only [heq] using hn x hx

/-- Normality of the pullback sequence through an open surjection implies
normality downstairs. No injectivity or absence of branch points is assumed. -/
theorem normalSequence_of_open_surjection
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [UniformSpace Z] [T2Space Z] (p : X → Y)
    (hp : IsOpenMap p) (hs : Surjective p) (F : ℕ → Y → Z)
    (h : ComplexDynamics.IsNormalSequenceOn (fun n x => F n (p x)) univ) :
    ComplexDynamics.IsNormalSequenceOn F univ := by
  intro φ hφ
  obtain ⟨ψ, hψ, g, hg⟩ := h φ hφ
  let i : X → (univ : Set X) := fun x => ⟨x, mem_univ x⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  obtain ⟨l, _, hl⟩ := exists_locallyUniform_limit_of_open_surjection p hp hs
    (fun n => F (φ (ψ n))) (g ∘ i) (hg.comp i hi)
  exact ⟨ψ, hψ, l ∘ Subtype.val, hl.comp Subtype.val continuous_subtype_val⟩


/-- Normality descends to the image of a set when the restricted map is open. -/
theorem normalSequenceOn_image_of_open
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [UniformSpace Z] [T2Space Z] (p : X → Y) (U : Set X)
    (hp : IsOpenMap (fun x : U => p x)) (F : ℕ → Y → Z)
    (h : ComplexDynamics.IsNormalSequenceOn (fun n x => F n (p x)) U) :
    ComplexDynamics.IsNormalSequenceOn F (p '' U) := by
  let q : U → p '' U := fun x => ⟨p x, ⟨x, x.property, rfl⟩⟩
  have hq : IsOpenMap q := hp.codRestrict _
  have hs : Surjective q := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  intro φ hφ
  obtain ⟨ψ, hψ, g, hg⟩ := h φ hφ
  obtain ⟨l, _, hl⟩ := exists_locallyUniform_limit_of_open_surjection q hq hs
    (fun n (y : p '' U) => F (φ (ψ n)) y) g hg
  exact ⟨ψ, hψ, l, hl⟩

end MCWDClassification
