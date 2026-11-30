module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- A circle has no continuous injective real coordinate: deleting one
point preserves connectedness, whereas deleting an interior real value does not. -/
theorem not_injective_circle_real (f : Circle → ℝ) (hf : Continuous f) :
    ¬ Injective f := by
  intro hi
  have haux : ∀ a b : Circle, f a < f b → False := by
    intro a b hlt
    obtain ⟨t, hat, htb⟩ := exists_between hlt
    obtain ⟨c, hc⟩ := intermediate_value_univ a b hf ⟨hat.le, htb.le⟩
    have hac : a ≠ c := by intro h; subst c; linarith
    have hbc : b ≠ c := by intro h; subst c; linarith
    have hp := (Circle.isPathConnected_compl_singleton c).isConnected.isPreconnected
    obtain ⟨d, hd, hdt⟩ := hp.intermediate_value
      (show a ∈ ({c} : Set Circle)ᶜ from hac)
      (show b ∈ ({c} : Set Circle)ᶜ from hbc) hf.continuousOn ⟨hat.le, htb.le⟩
    exact hd (hi (hdt.trans hc.symm))
  have hab : (1 : Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  rcases lt_or_gt_of_ne (fun h => hab (hi h)) with h | h
  · exact haux 1 (-1) h
  · exact haux (-1) 1 h

/-- A simply connected locally path connected space cannot retract onto
an embedded circle. This is the elementary lifting obstruction needed for
closed-disc images, using Mathlib's real covering of the circle. -/
theorem no_circle_embedding_through_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : X → Circle) (s : Circle → X) (hf : Continuous f) (hs : Continuous s)
    (hfs : Injective (f ∘ s)) : False := by
  let p : ℝ → Circle := AddCircle.homeomorphCircle' ∘
    ((↑) : ℝ → AddCircle (2 * Real.pi))
  have hp : IsCoveringMap p := (AddCircle.isCoveringMap_coe
    (2 * Real.pi)).homeomorph_comp AddCircle.homeomorphCircle'
  let x0 := s 1
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (f x0)
  have h0 : p t0 = f x0 := ht0
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf⟩ x0 t0 h0
  apply not_injective_circle_real (g ∘ s) (g.continuous.comp hs)
  intro a b h
  apply hfs
  exact (congrFun hg (s a)).symm.trans ((congrArg p h).trans (congrFun hg (s b)))

end MCWDClassification
