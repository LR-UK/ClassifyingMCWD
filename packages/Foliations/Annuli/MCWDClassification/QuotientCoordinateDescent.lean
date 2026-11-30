module
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
open Function Topology
noncomputable section
namespace MCWDClassification

/-- Two quotient maps with identical fibres identify their codomains,
with an explicit commuting identity. This is used to descend coordinates
from a universal cover to the surface. -/
theorem exists_homeomorph_of_quotientMaps_same_fibres
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(X, Z)) (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hrel : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ E : Y ≃ₜ Z, ∀ x, E (f x) = g x := by
  have hgf : FactorsThrough g f := fun {a b} h => (hrel a b).mp h
  have hfg : FactorsThrough f g := fun {a b} h => (hrel a b).mpr h
  let F := hf.lift g hgf
  let G := hg.lift f hfg
  have hF (x : X) : F (f x) = g x :=
    congrArg (fun k : C(X, Z) => k x) (hf.lift_comp g hgf)
  have hG (x : X) : G (g x) = f x :=
    congrArg (fun k : C(X, Y) => k x) (hg.lift_comp f hfg)
  refine ⟨{ toFun := F, invFun := G, left_inv := ?_, right_inv := ?_, continuous_toFun := F.continuous, continuous_invFun := G.continuous }, hF⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    rw [hF, hG]
  · intro z
    obtain ⟨x, rfl⟩ := hg.surjective z
    rw [hG, hF]

end MCWDClassification
