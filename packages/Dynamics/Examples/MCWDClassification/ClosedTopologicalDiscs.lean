module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section
open Set Metric Function
namespace MCWDClassification

/-- A closed topological disc, including its boundary, is homeomorphic to
a positive-radius closed round disc. Used for the finite deleted families
in the source proof of Proposition 7.1. -/
def IsClosedTopologicalDisc (A : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Nonempty (closedBall (0 : ℂ) r ≃ₜ A)

namespace IsClosedTopologicalDisc

theorem nonempty {A : Set ℂ} (hA : IsClosedTopologicalDisc A) : A.Nonempty := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hA
  exact ⟨e ⟨0, mem_closedBall_self hr.le⟩, (e ⟨0, mem_closedBall_self hr.le⟩).property⟩

theorem isCompact {A : Set ℂ} (hA : IsClosedTopologicalDisc A) : IsCompact A := by
  obtain ⟨r, _, ⟨e⟩⟩ := hA
  let : CompactSpace (closedBall (0 : ℂ) r) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mpr e.compactSpace

theorem isConnected {A : Set ℂ} (hA : IsClosedTopologicalDisc A) : IsConnected A := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hA
  let : ContractibleSpace (closedBall (0 : ℂ) r) :=
    (convex_closedBall (0 : ℂ) r).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
  have heq : range (fun x : closedBall (0 : ℂ) r => (e x : ℂ)) = A := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hz
      obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  rw [← heq]
  exact isConnected_range (continuous_subtype_val.comp e.continuous)

theorem homeomorphic {A B : Set ℂ} (hA : IsClosedTopologicalDisc A) (e : A ≃ₜ B) :
    IsClosedTopologicalDisc B := by
  obtain ⟨r, hr, ⟨f⟩⟩ := hA
  exact ⟨r, hr, ⟨f.trans e⟩⟩

/-- Compact injective images retain closed-disc topology. -/
theorem image {A : Set ℂ} (hA : IsClosedTopologicalDisc A) (f : ℂ → ℂ)
    (hf : ContinuousOn f A) (hi : InjOn f A) : IsClosedTopologicalDisc (f '' A) := by
  let F : A → ℂ := fun x => f x
  have hF : Continuous F := hf.domRestrict
  have hiF : Injective F := fun x y h => Subtype.ext (hi x.property y.property h)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have hr : range F = f '' A := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact hA.homeomorphic ((hF.isClosedEmbedding hiF).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr))

end IsClosedTopologicalDisc
end MCWDClassification
