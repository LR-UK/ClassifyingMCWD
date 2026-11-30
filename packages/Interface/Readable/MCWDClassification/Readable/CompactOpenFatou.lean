module
public import MCWDClassification.Readable.CompactOpenNormalFamily
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics
public import RiemannDynamics.NormalFamilies.Spherical
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
namespace MCWDClassification

/-- The Fatou set, using relative compactness in the compact-open topology on
continuous sphere-valued maps. Iterates must be defined on the neighbourhood. -/
def compactOpenFatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ V : Opens ℂ, z ∈ V ∧
    (∀ w ∈ V, ∀ n : ℕ, AnalyticAt ℂ f ((f^[n]) w)) ∧
    IsCompact (closure {g : C(V, OnePoint ℂ) |
      ∃ n : ℕ, ∀ w : V, g w = ((f^[n]) w : OnePoint ℂ)})}

theorem continuousIterates_relativeCompact_iff
    (f : ℂ → ℂ) (V : Opens ℂ)
    (hV : ∀ w ∈ V, ∀ n : ℕ, AnalyticAt ℂ f ((f^[n]) w)) :
    IsCompact (closure {g : C(V, OnePoint ℂ) |
      ∃ n : ℕ, ∀ w : V, g w = ((f^[n]) w : OnePoint ℂ)}) ↔
    @ComplexDynamics.IsNormalSequenceOn ℂ (OnePoint ℂ) _ ComplexDynamics.riemannSphereUniformSpace
      (fun n z => ((f^[n]) z : OnePoint ℂ)) (V : Set ℂ) := by
  let : UniformSpace (OnePoint ℂ) := ComplexDynamics.riemannSphereUniformSpace
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have hc (n : ℕ) : Continuous (fun w : V => ((f^[n]) w : OnePoint ℂ)) := by
    apply OnePoint.continuous_coe.comp
    apply continuousOn_iff_continuous_domRestrict.mp
    apply ComplexDynamics.continuousOn_iterate_of_mapsTo f {w | AnalyticAt ℂ f w} V
      (fun w hw => hw.continuousAt.continuousWithinAt) n
    intro k hk w hw
    exact hV w hw k
  let F : ℕ → C(V, OnePoint ℂ) := fun n => ⟨_, hc n⟩
  have family : {g : C(V, OnePoint ℂ) |
      ∃ n : ℕ, ∀ w : V, g w = ((f^[n]) w : OnePoint ℂ)} = range F := by
    ext g
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, ContinuousMap.ext (fun w => (hn w).symm)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, fun w => rfl⟩
  rw [family, continuousMap_isCompact_closure_range_iff]
  constructor
  · intro h k hk
    obtain ⟨j, hj, a, ha⟩ := h k hk
    exact ⟨j, hj, a, ha⟩
  · intro h k hk
    obtain ⟨j, hj, a, ha⟩ := h k hk
    have hca : Continuous a :=
      ha.continuous (Frequently.of_forall (fun n => hc (k (j n))))
    exact ⟨j, hj, ⟨a, hca⟩, ha⟩

/-- The compact-open Fatou set agrees with the existing sphere-valued
subsequence definition, so the dynamics proofs can be transported unchanged. -/
theorem compactOpenFatouSet_eq (f : WanderingDynamics.PlaneMeromorphicMap) :
    compactOpenFatouSet f.representative = f.fatouSet := by
  ext z
  constructor
  · rintro ⟨V, hz, hV, hcompact⟩
    refine ⟨V, V.isOpen, hz, ?_, ?_⟩
    · exact fun w hw n => hV w hw n
    · exact (continuousIterates_relativeCompact_iff f.representative V hV).mp hcompact
  · rintro ⟨V, hopen, hz, hvalid, hnormal⟩
    have hV : ∀ w ∈ (⟨V, hopen⟩ : Opens ℂ), ∀ n : ℕ,
        AnalyticAt ℂ f.representative ((f.representative^[n]) w) :=
      fun w hw n => hvalid hw n
    exact ⟨⟨V, hopen⟩, hz, hV,
      (continuousIterates_relativeCompact_iff f.representative ⟨V, hopen⟩ hV).mpr hnormal⟩
end MCWDClassification
