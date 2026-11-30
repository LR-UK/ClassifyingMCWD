module
public import MCWDClassification.ThinContractingPairs
public import MCWDClassification.ThinPositiveLimitPairs

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The two modes in the thin infinitesimally semi-contracting case of
Theorem 6.1: every nonexceptional pair has one of the two behaviours,
and each behaviour is realised. Strict inequality excludes eventual
constancy, rather than merely asserting a positive limit. -/
theorem thin_semicontracting_two_modes (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hF : F.InfinitesimallySemiContracting) :
    (∀ x y : F.U 0, ¬ F.EventuallyCoincident x y →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ∨
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y) ∧
    (∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)) ∧
    (∃ x y : F.U 0, ¬ F.EventuallyCoincident x y ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n x y) := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hF z).1
  refine ⟨?_, F.exists_contracting_pair_of_thin_noncontracting hthin hnc,
    F.exists_semicontracting_pair_of_thin_infinitesimallySemiContracting hthin hF⟩
  intro x y hne
  by_cases hzero : Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)
  · exact Or.inl hzero
  · exact Or.inr ⟨F.orbitDistanceLimit x y,
      (F.orbitDistanceLimit_pos_iff_not_contracting x y).mpr hzero,
      F.orbitDistance_tendsto_limit x y,
      F.orbitDistanceLimit_lt_of_infinitesimallySemiContracting hF x y hne⟩

end MCWDClassification.HyperbolicSystem
