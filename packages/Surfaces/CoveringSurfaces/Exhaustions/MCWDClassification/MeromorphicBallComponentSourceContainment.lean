module
public import MCWDClassification.MeromorphicFatouPreimages

@[expose] public section
open Set Function Metric
namespace WanderingDynamics.PlaneMeromorphicMap

/-- An ACTUAL small-ball preimage component through a point of a given
forward Fatou source remains in that SAME source, by the existing exact
preimage-component identity and component monotonicity. -/
theorem ball_preimage_component_subset_forwardComponent
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a b : ℂ} {R : ℝ}
    (hball : ball b R ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (ha : a ∈ (f.forwardComponent z n : Set ℂ)) :
    connectedComponentIn (f.regularPreimage (ball b R)) a ⊆
      (f.forwardComponent z n : Set ℂ) := by
  have haa := ha
  rw [f.forwardComponent_eq_regularPreimageComponent hn hz n] at haa ⊢
  rw [connectedComponentIn_eq haa]
  apply connectedComponentIn_mono a
  intro w hw
  exact ⟨hw.1,hball hw.2⟩

end WanderingDynamics.PlaneMeromorphicMap
