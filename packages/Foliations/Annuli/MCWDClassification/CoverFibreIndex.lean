module
public import MCWDClassification.CoverFibreParameters
public import Mathlib.GroupTheory.Index

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]

/-- Inverting the parameters converts the fibre relation to left cosets. -/
theorem coverFibreParam_inv_eq_iff (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ u, (Φ γ).val.val (e u) = e (γ.val.val u))
    (a : unitDisc) (δ ε : discDeckGroup q) :
    coverFibreParam p q f e hfac a δ⁻¹ = coverFibreParam p q f e hfac a ε⁻¹ ↔
      δ⁻¹ * ε ∈ Φ.range := by
  rw [coverFibreParam_eq_iff p q f e hfac Φ hΦ]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hγ]
    simp
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hγ]
    simp

/-- The covering fibre is in bijection with cosets of the induced deck image.
This is the degree/index identification used at source line 798. -/
def coverFibreQuotientEquiv (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ u, (Φ γ).val.val (e u) = e (γ.val.val u))
    (a : unitDisc) : (discDeckGroup q ⧸ Φ.range) ≃ {x : M // f x = q.projection a} := by
  let t : (discDeckGroup q ⧸ Φ.range) → {x : M // f x = q.projection a} :=
    Quotient.lift (fun δ => coverFibreParam p q f e hfac a δ⁻¹) (by
      intro δ ε hδε
      exact (coverFibreParam_inv_eq_iff p q f e hfac Φ hΦ a δ ε).mpr
        (QuotientGroup.leftRel_apply.mp hδε))
  apply Equiv.ofBijective t
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro δ ε he
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr
      ((coverFibreParam_inv_eq_iff p q f e hfac Φ hΦ a δ ε).mp he)
  · intro x
    obtain ⟨δ, hδ⟩ := coverFibreParam_surjective p q f e hfac a x
    refine ⟨QuotientGroup.mk δ⁻¹, ?_⟩
    change coverFibreParam p q f e hfac a (δ⁻¹)⁻¹ = x
    simpa using hδ

/-- The cardinality of every covering fibre equals the image subgroup index. -/
theorem coverFibre_card_eq_index (p : DiscCover M) (q : DiscCover N) (f : M → N)
    (e : unitDisc ≃ₜ unitDisc) (hfac : ∀ u, q.projection (e u) = f (p.projection u))
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ u, (Φ γ).val.val (e u) = e (γ.val.val u)) (a : unitDisc) :
    Nat.card {x : M // f x = q.projection a} = Φ.range.index :=
  (Nat.card_congr (coverFibreQuotientEquiv p q f e hfac Φ hΦ a)).symm

end MCWDClassification
