module
public import MCWDClassification.Prop52FuchsianDisplacementNeighborhood
public import MCWDClassification.DeckTopology
public import MCWDClassification.DeckTorsionFree
public import Mathlib.Algebra.Group.Commute.Hom

@[expose] public section
open Set Function Filter Topology
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
universe u

/-- A single displacement threshold applies at ANY recentered point of
ANY actual universal disc cover. Recentring changes the actual cover,
whose deck group remains proved discrete and torsion-free. -/
theorem prop52_exists_recentered_deck_displacement_commutation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
      (r : DiscAut) (e f : discDeckGroup p), e ≠ 1 → f ≠ 1 →
      ‖((r*e.val*r⁻¹).val discZero : ℂ)‖ < ε →
      ‖((r*f.val*r⁻¹).val discZero : ℂ)‖ < ε → Commute e.val f.val := by
  obtain ⟨ε,hε,hcomm⟩ := prop52_exists_fuchsian_zero_displacement_commutation
  refine ⟨ε,hε,?_⟩
  intro M _ _ _ _ p r e f he hf he0 hf0
  let q : DiscCover M :=
    { projection := p.projection ∘ r.val.symm
      holomorphic := p.holomorphic.comp r.property.2
      covering := p.covering.comp_homeomorph r.val.symm
      surjective := p.surjective.comp r.val.symm.surjective }
  have hdeck (g : discDeckGroup p) : r*g.val*r⁻¹ ∈ discDeckGroup q := by
    intro a
    change p.projection (r.val.symm (r.val (g.val.val (r.val.symm a)))) =
      p.projection (r.val.symm a)
    rw [Homeomorph.symm_apply_apply,g.property]
  have hfree (g : discDeckGroup p) (hg : g ≠ 1) :
      ∀ a : unitDisc, (r*g.val*r⁻¹).val a ≠ a := by
    intro a hfix
    change r.val (g.val.val (r.val.symm a)) = a at hfix
    apply discDeckGroup_fixed_point_free p g hg (r.val.symm a)
    apply r.val.injective
    rw [r.val.apply_symm_apply]
    exact hfix
  have hc : Commute (r*e.val*r⁻¹) (r*f.val*r⁻¹) :=
    hcomm (discDeckClosedSubgroup q) ⟨discDeckGroup_discrete q,discDeckGroup_torsionFree q⟩
      _ (hdeck e) _ (hdeck f) (hfree e he) (hfree f hf) he0 hf0
  exact Commute.of_map (MulAut.conj r).injective hc
end MCWDClassification
