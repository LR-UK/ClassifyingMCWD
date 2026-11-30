module
public import MCWDClassification.ProperHolomorphicPreimageComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Every actual preimage component over a relatively compact connected
subdomain maps onto that subdomain. Properness supplies the compact
closure and boundary mapping already proved for this same component. -/
theorem proper_holomorphic_preimage_component_surjective
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    {a : ℂ} (ha : a ∈ (U : Set ℂ) ∩ f ⁻¹' Ω) :
    f '' connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a = Ω := by
  let W := (U : Set ℂ) ∩ f ⁻¹' Ω
  let A := connectedComponentIn W a
  obtain ⟨hAo, hAc, hAk, hclU, hmapF⟩ :=
    proper_holomorphic_preimage_component_properties U V hm hf hp Ω hΩ hΩc hΩV ha
  have hAU : A ⊆ (U : Set ℂ) := (connectedComponentIn_subset W a).trans inter_subset_left
  have hAΩ : MapsTo f A Ω := fun x hx => (connectedComponentIn_subset W a hx).2
  let g : U → ℂ := fun x => f x
  have hgo : IsOpenMap g := V.isOpen.isOpenMap_subtype_val.comp ho
  have hImEq : f '' A = g '' ((Subtype.val : U → ℂ) ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hImOpen : IsOpen (f '' A) := by
    rw [hImEq]
    exact hgo _ (hAo.preimage continuous_subtype_val)
  have hFcompact : IsCompact (f '' closure A) :=
    hAk.image_of_continuousOn (hf.continuousOn.mono hclU)
  have hImClosed : f '' A = Ω ∩ f '' closure A := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨hAΩ hx, x, subset_closure hx, rfl⟩
    · rintro y ⟨hyΩ, x, hx, rfl⟩
      by_cases hxA : x ∈ A
      · exact ⟨x, hxA, rfl⟩
      · have hxF : x ∈ frontier A := ⟨hx, fun hxi => hxA (interior_subset hxi)⟩
        exact False.elim ((hmapF hxF).2 (hΩ.interior_eq.symm ▸ hyΩ))
  have hOtherOpen : IsOpen (Ω \ f '' closure A) := hΩ.sdiff hFcompact.isClosed
  have hdis : Disjoint (f '' A) (Ω \ f '' closure A) := by
    apply disjoint_left.mpr
    intro y hy hyOther
    exact hyOther.2 ((hImClosed.subset hy).2)
  have hcover : Ω ⊆ f '' A ∪ (Ω \ f '' closure A) := by
    intro y hy
    by_cases hyF : y ∈ f '' closure A
    · exact Or.inl (hImClosed.symm ▸ ⟨hy, hyF⟩)
    · exact Or.inr ⟨hy, hyF⟩
  have hne : (Ω ∩ f '' A).Nonempty :=
    ⟨f a, ha.2, a, mem_connectedComponentIn ha, rfl⟩
  exact hAΩ.image_subset.antisymm
    (hΩconn.isPreconnected.subset_left_of_subset_union hImOpen hOtherOpen hdis hcover hne)

end MCWDClassification
