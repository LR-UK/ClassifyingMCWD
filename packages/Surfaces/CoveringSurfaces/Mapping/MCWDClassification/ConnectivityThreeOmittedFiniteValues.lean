module
public import MCWDClassification.SphereConnectivity
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
open scoped OnePoint
namespace MCWDClassification

/-- If at most one FINITE point is omitted, the sphere complement has at
most two components, with infinity explicitly included. This is only the
native set/component cardinal comparison, not planar uniformization. -/
theorem sphereConnectivity_le_two_of_subsingleton_planar_complement
    (V : Set ℂ) (hV : Vᶜ.Subsingleton) : sphereConnectivity V ≤ 2 := by
  have heq : sphereComplement V = {(∞ : OnePoint ℂ)} ∪ ((↑) : ℂ → OnePoint ℂ) '' Vᶜ := by
    ext z
    cases z with
    | infty => simp [sphereComplement]
    | coe a => simp [sphereComplement]
  have hcc : sphereConnectivity V ≤ (sphereComplement V).encard := by
    change ENat.card (ConnectedComponents (sphereComplement V)) ≤ ENat.card (sphereComplement V)
    exact ENat.card_le_card_of_injective
      (Function.Embedding.ofSurjective ConnectedComponents.mk ConnectedComponents.surjective_coe).injective
  have hsmall : (Vᶜ).encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hV
  apply hcc.trans
  rw [heq]
  calc
    ({(∞ : OnePoint ℂ)} ∪ ((↑) : ℂ → OnePoint ℂ) '' Vᶜ).encard ≤
        ({(∞ : OnePoint ℂ)} : Set (OnePoint ℂ)).encard +
          (((↑) : ℂ → OnePoint ℂ) '' Vᶜ).encard := encard_union_le _ _
    _ ≤ 1+1 := add_le_add (by simp) ((encard_image_le _ _).trans hsmall)
    _ = 2 := by norm_num

/-- The actual connectivity>=3 hypothesis supplies TWO DISTINCT omitted
finite values; the third omitted sphere value is infinity. -/
theorem exists_two_distinct_planar_complement_of_connectivity_ge_three
    {V : Set ℂ} (hthree : 3 ≤ sphereConnectivity V) :
    ∃ a ∉ V,∃ b ∉ V,a ≠ b := by
  by_contra hn
  push Not at hn
  have hs : Vᶜ.Subsingleton := fun a ha b hb => hn a ha b hb
  have hh : (3 : ℕ∞) ≤ 2 := hthree.trans
    (sphereConnectivity_le_two_of_subsingleton_planar_complement V hs)
  norm_num at hh

end MCWDClassification
