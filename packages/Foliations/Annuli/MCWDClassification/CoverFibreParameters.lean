module
public import MCWDClassification.DeckHomomorphisms

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]

/-- Parameterise a fibre of the descended map by target deck transformations.
This is the covering-fibre construction behind the index statement at line 798. -/
def coverFibreParam (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (a : unitDisc) (δ : discDeckGroup q) : {x : M // f x = q.projection a} :=
  ⟨p.projection (e.symm (δ.val.val a)), by
    rw [← hfac, e.apply_symm_apply, δ.property]⟩

/-- Every point of the descended fibre is represented, by deck transitivity. -/
theorem coverFibreParam_surjective (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (a : unitDisc) : Surjective (coverFibreParam p q f e hfac a) := by
  intro x
  obtain ⟨u, hu⟩ := p.surjective x.val
  have hq : q.projection a = q.projection (e u) := by
    rw [hfac u, hu, x.property]
  obtain ⟨δ, hδ⟩ := exists_discDeckGroup_element q a (e u) hq
  refine ⟨δ, Subtype.ext ?_⟩
  change p.projection (e.symm (δ.val.val a)) = x.val
  rw [hδ, e.symm_apply_apply, hu]

/-- Two parameters represent the same fibre point exactly when they differ
by the image of a source deck transformation acting on the left. -/
theorem coverFibreParam_eq_iff (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ u, (Φ γ).val.val (e u) = e (γ.val.val u))
    (a : unitDisc) (δ ε : discDeckGroup q) :
    coverFibreParam p q f e hfac a δ = coverFibreParam p q f e hfac a ε ↔
      ∃ γ : discDeckGroup p, δ = Φ γ * ε := by
  constructor
  · intro he
    have hp : p.projection (e.symm (ε.val.val a)) =
        p.projection (e.symm (δ.val.val a)) := (congrArg Subtype.val he).symm
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p _ _ hp
    refine ⟨γ, ?_⟩
    apply discDeckGroup_eval_injective q a
    change δ.val.val a = (Φ γ).val.val (ε.val.val a)
    have hc := hΦ γ (e.symm (ε.val.val a))
    rw [e.apply_symm_apply, hγ, e.apply_symm_apply] at hc
    exact hc.symm
  · rintro ⟨γ, rfl⟩
    apply Subtype.ext
    change p.projection (e.symm ((Φ γ).val.val (ε.val.val a))) =
      p.projection (e.symm (ε.val.val a))
    have he : e.symm ((Φ γ).val.val (ε.val.val a)) = γ.val.val (e.symm (ε.val.val a)) := by
      apply e.injective
      rw [e.apply_symm_apply, ← hΦ γ, e.apply_symm_apply]
    rw [he, γ.property]

end MCWDClassification
