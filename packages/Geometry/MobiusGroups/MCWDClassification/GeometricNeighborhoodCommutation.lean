module
public import MCWDClassification.KernelNeighborhoodCommutation
public import MCWDClassification.CommutationLimits
public import MCWDClassification.FinitelyGeneratedNormalClosure

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The small-element geometric-limit argument, conditional on the explicit
Zassenhaus neighborhood property. This does not assert existence of that
neighborhood or complete the manuscript's external group theorem. -/
theorem geometric_limit_commute_of_kernel_neighborhood
    (H : ℕ → ClosedSubgroup DiscAut) (D : Set DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) D)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : DiscAut)) atTop (𝓝 1))
    (U : Set DiscAut) (hU : U ∈ 𝓝 (1 : DiscAut))
    (hZ : ∀ T : Set DiscAut, T ⊆ U → DiscreteTopology (Subgroup.closure T) →
      Group.IsNilpotent (Subgroup.closure T))
    (a b : DiscAut) (ha : a ∈ D) (hb : b ∈ D) : Commute a b := by
  classical
  obtain ⟨ρ, ρLimit, hconv, hrange, _, _, hne, hw, ha', hb'⟩ :=
    fuchsian_three_generator_representations H D hH hlim g hg ht a b ha hb
  obtain ⟨S, _, hgen⟩ := exists_finite_symmetric_generators (A := FreeGroup (Fin 3))
  have hc := eventually_commuting_images_of_kernel_neighborhood S (FreeGroup.of 0)
    hgen H hH ρ ρLimit hrange hconv hw hne U hU hZ
  have hab := commute_of_tendsto_eventually (hconv (FreeGroup.of 1))
    (hconv (FreeGroup.of 2)) (hc.mono (fun n hn => hn _ _))
  simpa only [ha', hb'] using hab

end MCWDClassification
