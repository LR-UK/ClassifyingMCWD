/-
Pinned capping reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original module: DifferentialGeometry.Topology.Category.TopCat.Adjunction. Original project Apache-2.0 licence retained.
Local adaptation: module/public exposure, import prefix and Lean compatibility only.
Original SHA-256: 79150c080d6d354ae990612e48589ce4a0f815ce3eecc36fda2d7ebf45d4914f.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.Attachment.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

@[expose] public section
set_option backward.isDefEq.respectTransparency false


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace DifferentialGeometry.TopCat.Adjunction
universe u
variable {A B X : TopCat.{u}} (i : A ⟶ B) (φ : A ⟶ X)


def cellMap : B ⟶ TopCat.of (AdjunctionSpace i φ) :=
  TopCat.ofHom ⟨adjunctionCell i φ, continuous_adjunctionCell i φ⟩


def lowerMap : X ⟶ TopCat.of (AdjunctionSpace i φ) :=
  TopCat.ofHom ⟨adjunctionLower (i := i) φ, continuous_adjunctionLower i φ⟩


theorem isPushout : IsPushout i φ (cellMap i φ) (lowerMap i φ) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · ext a
    exact adjunction_coherence i φ a
  · apply PushoutCocone.isColimitAux'
    intro s
    let f : B ⊕ X → s.pt := Sum.elim s.inl s.inr
    have hr : ∀ a b : B ⊕ X, adjunctionRel i φ a b → f a = f b := by
      rintro a b ⟨x, h | h⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ConcreteCategory.congr_hom s.condition x
      · rcases h with ⟨rfl, rfl⟩
        exact (ConcreteCategory.congr_hom s.condition x).symm
    let l : TopCat.of (AdjunctionSpace i φ) ⟶ s.pt := TopCat.ofHom
      ⟨Quot.lift f hr, continuous_adjunction_lift i φ hr
        (s.inl.hom.continuous.sumElim s.inr.hom.continuous)⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · ext x
      rfl
    · ext x
      rfl
    · intro m hm hb
      ext q
      induction q using Quot.inductionOn with
      | h v =>
        cases v with
        | inl v => exact ConcreteCategory.congr_hom hm v
        | inr v => exact ConcreteCategory.congr_hom hb v

end DifferentialGeometry.TopCat.Adjunction
