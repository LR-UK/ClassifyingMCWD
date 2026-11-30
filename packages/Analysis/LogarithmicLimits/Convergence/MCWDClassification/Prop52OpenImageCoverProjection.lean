module
public import MCWDClassification.OpenDomainTranslationQuotient
public import Mathlib.Topology.Sets.Opens

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification

/-- Restrict an actual holomorphic covering to any open subdomain, with
codomain its actual open image. No injectivity of that restriction is used. -/
theorem prop52_exists_open_image_projection
    (U V W : TopologicalSpace.Opens ℂ) (hW : (W : Set ℂ) ⊆ U)
    (p : U → V) (hp : IsCoveringMap p)
    (hhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) :
    ∃ (B : TopologicalSpace.Opens ℂ) (q : C(W,B)),
      (∀ a : W, (q a : ℂ) = (p ⟨a,hW a.property⟩ : ℂ)) ∧
      (B : Set ℂ) = Set.range (fun a : W => (p ⟨a,hW a.property⟩ : ℂ)) ∧
      IsQuotientMap q ∧ IsLocalHomeomorph q ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := by
  let i : W → U := Set.inclusion hW
  have hi : IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.inclusion hW (W.isOpen.preimage continuous_subtype_val)
  have hih : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i := by
    apply (mdifferentiable_subtypeVal_comp_iff U i).mp
    exact mdifferentiable_subtype_val W
  let f : W → ℂ := fun a => (p (i a) : ℂ)
  have hf : IsLocalHomeomorph f :=
    V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (hp.isLocalHomeomorph.comp hi.isLocalHomeomorph)
  have hfh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
    (mdifferentiable_subtype_val V).comp (hhp.comp hih)
  let B : TopologicalSpace.Opens ℂ := ⟨Set.range f,hf.isOpenMap.isOpen_range⟩
  let q : C(W,B) := ⟨fun a => ⟨f a,⟨a,rfl⟩⟩,hf.continuous.subtype_mk _⟩
  have hqsur : Surjective q := by
    rintro ⟨b,a,rfl⟩
    exact ⟨a,rfl⟩
  have hf' : IsLocalHomeomorph ((Subtype.val : B → ℂ) ∘ q) := hf
  have hql : IsLocalHomeomorph q :=
    hf'.of_comp B.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph q.continuous
  have hqh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q :=
    (mdifferentiable_subtypeVal_comp_iff B q).mp hfh
  exact ⟨B,q,fun _ => rfl,rfl,
    hql.isOpenMap.isQuotientMap q.continuous hqsur,hql,hqh⟩
end MCWDClassification
