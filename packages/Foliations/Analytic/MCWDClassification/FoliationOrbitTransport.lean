module
public import MCWDClassification.UniqueContractingFoliations
public import MCWDClassification.MeromorphicWanderingBehaviour

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Forward leaf preservation propagates to every iterate. This asserts
inclusion in the target leaf, not equality of whole leaf images. -/
theorem mapsTo_orbit_leaf_of_step
    (F : HyperbolicSystem) (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hstep : ∀ n a, MapsTo (F.map n) ((C n).leaf a)
      ((C (n + 1)).leaf (F.map n a))) (n : ℕ) (a : F.U 0) :
    MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) := by
  intro x hx
  induction n with
  | zero => exact hx
  | succ n ih => exact hstep n _ ih

/-- Under the revised definition, coincidence at any time forces
coincidence at the chosen common cutoff. No initial-leaf injectivity is claimed. -/
theorem HyperbolicSystem.IsEventuallyIsometricFoliationFrom.orbit_eq_implies_eq_at_cutoff
    {F : HyperbolicSystem} {C : SingularAnalyticFoliation (F.U 0)} {n₀ : ℕ}
    (hC : F.IsEventuallyIsometricFoliationFrom C n₀) {a x y : F.U 0}
    (hx : x ∈ C.leaf a) (hy : y ∈ C.leaf a) (n : ℕ)
    (heq : F.orbit x n = F.orbit y n) : F.orbit x n₀ = F.orbit y n₀ := by
  by_contra hne
  exact hC.not_eventuallyCoincident hx hy hne ⟨n, heq⟩

/-- The independently proved contracting foliation is unique at every time,
and all iterates preserve its leaves in the inclusion sense. -/
theorem exists_unique_contracting_foliations_with_orbit_maps
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) :
    ∃ C : ∀ k, SingularAnalyticFoliation (F.U k),
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      (∀ n a, MapsTo (fun x => F.orbit x n) ((C 0).leaf a)
        ((C n).leaf (F.orbit a n))) ∧
      ∀ k, (F.shift k).IsContractingFoliation (C k) ∧
        ∀ D : SingularAnalyticFoliation (F.U k),
          (F.shift k).IsContractingFoliation D → ∀ a, D.leaf a = (C k).leaf a := by
  obtain ⟨C, hstep, hu⟩ := exists_unique_contracting_foliations F hnc hthin
  exact ⟨C, hstep, mapsTo_orbit_leaf_of_step F C hstep, hu⟩

end MCWDClassification

namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Contracting foliation uniqueness and iterate leaf preservation on the
actual forward components, with original wandering-domain hypotheses. -/
theorem wandering_unique_contracting_foliations_with_orbit_maps
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hnc : ¬ f.WanderingInfinitesimallyContracting hU)
    (hthin : f.WanderingEssentiallyThin hU) :
    ∃ C : ∀ k, SingularAnalyticFoliation ((f.wanderingModel hU).U k),
      (∀ k a, MapsTo ((f.wanderingModel hU).map k) ((C k).leaf a)
        ((C (k + 1)).leaf ((f.wanderingModel hU).map k a))) ∧
      (∀ n a, MapsTo (fun x => (f.wanderingModel hU).orbit x n) ((C 0).leaf a)
        ((C n).leaf ((f.wanderingModel hU).orbit a n))) ∧
      ∀ k, ((f.wanderingModel hU).shift k).IsContractingFoliation (C k) ∧
        ∀ D : SingularAnalyticFoliation ((f.wanderingModel hU).U k),
          ((f.wanderingModel hU).shift k).IsContractingFoliation D →
            ∀ a, D.leaf a = (C k).leaf a := by
  apply exists_unique_contracting_foliations_with_orbit_maps
  · exact fun h => hnc ((f.wanderingInfinitesimallyContracting_iff hU).mpr h)
  · exact (f.wanderingEssentiallyThin_iff hU).mp hthin

end WanderingDynamics.PlaneMeromorphicMap
