module
public import MCWDClassification.RegionTranslationParameters
public import MCWDClassification.DiscreteTranslationGroups

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A coordinate embedding on the invariant lifted region makes its
translation-parameter image discrete. The inverse evaluation map lands
in a discrete fibre of the actual covering. -/
theorem regionTranslationParameter_range_discrete
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V)
    (hq : IsEmbedding (fun x : V => q x))
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    DiscreteTopology (regionTranslationParameterHom p V q a ha ht).range := by
  let H := regionTranslationParameterHom p V q a ha ht
  let δ : H.range → discRegionStabilizer p V := fun s => s.property.choose
  have hδ (s : H.range) : H (δ s) = s.val := s.property.choose_spec
  have hm (s : H.range) : (δ s).val.val.val a ∈ V :=
    (show (δ s).val.val.val '' V = V from (δ s).property).subset
      (mem_image_of_mem (δ s).val.val.val ha)
  let ev : H.range → V := fun s => ⟨(δ s).val.val.val a, hm s⟩
  have hcoord (s : H.range) : q (ev s) = q a + ((Multiplicative.toAdd s.val : ℝ) : ℂ) := by
    have hs := regionTranslationParameter_spec p V q a ha (δ s) (ht (δ s)) a ha
    have he : regionTranslationParameter p V q a (δ s) = Multiplicative.toAdd s.val :=
      congrArg Multiplicative.toAdd (hδ s)
    simpa only [he] using hs
  have hev : Continuous ev := by
    apply hq.continuous_iff.mpr
    have heq : (fun x : V => q x) ∘ ev =
        fun s : H.range => q a + ((Multiplicative.toAdd s.val : ℝ) : ℂ) := funext hcoord
    rw [heq]
    exact continuous_const.add (Complex.continuous_ofReal.comp
      (show Continuous (fun s : H.range => Multiplicative.toAdd s.val) from continuous_subtype_val))
  let F : Set unitDisc := p.projection ⁻¹' {p.projection a}
  let : DiscreteTopology F := (p.covering (p.projection a)).1
  let f : H.range → F := fun s => ⟨(ev s : unitDisc), (δ s).val.property a⟩
  have hf : Continuous f := (continuous_subtype_val.comp hev).subtype_mk _
  apply DiscreteTopology.of_continuous_injective hf
  intro s t hst
  have heval : (δ s).val.val.val a = (δ t).val.val.val a := congrArg Subtype.val hst
  have he : δ s = δ t := Subtype.ext (discDeckGroup_eval_injective p a heval)
  apply Subtype.ext
  exact (hδ s).symm.trans ((congrArg H he).trans (hδ t))

/-- The existing discrete real-subgroup classification now applies to the
region stabilizer itself, using only its local coordinate embedding. -/
theorem region_stabilizer_isCyclic_of_translation_coordinate
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V)
    (hq : IsEmbedding (fun x : V => q x))
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    IsCyclic (discRegionStabilizer p V) := by
  let H := regionTranslationParameterHom p V q a ha ht
  let : DiscreteTopology H.range := regionTranslationParameter_range_discrete p V q a ha hq ht
  let : OrderTopology (Multiplicative ℝ) := inferInstanceAs (OrderTopology ℝ)
  let : IsCyclic H.range := Subgroup.discrete_iff_cyclic.mpr inferInstance
  have hinj : InjOn q V := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hq.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  apply isCyclic_of_injective H.rangeRestrict
  intro γ δ h
  exact regionTranslationParameterHom_injective p V q a ha hinj ht (congrArg Subtype.val h)

end MCWDClassification
