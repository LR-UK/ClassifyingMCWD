module
public import MCWDClassification.SurfaceActualFiniteCapLocalExtensions
public import MCWDClassification.SurfaceFilledCoreInterior
public import MCWDClassification.SurfaceAmbientBoundaryCircleFamily

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification

/-- The same actual filling has disjoint parametrized cap disks with
local rim extensions and an open complement homeomorphic to the original
interior. All ambient boundary labels are recovered from the recorded
core family, rather than assumed as a second independent family. -/
theorem exists_disjoint_caps_with_local_extensions_and_original_interior
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList) :
    ∃ D : Finset (Set P),
      (∀ A ∈ D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
        IsClosedEmbedding e ∧ range e = A ∧ HasPrescribedDiskLocalExtensions e) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      IsOpen ((⋃ A ∈ D, A)ᶜ) ∧ Nonempty (S ≃ₜ ↥((⋃ A ∈ D, A)ᶜ)) := by
  classical
  obtain ⟨J,hJcover,hJJordan,hJdis,hlabels⟩ :=
    exists_ambient_boundary_family_of_core_family S K hcover hJordan hdis
  have hL : ∀ C ∈ K.toList, ∃ E ∈ J, C = (Subtype.val : closure S → X) ⁻¹' E := by
    intro C hC
    exact hlabels C (by simpa using hC)
  obtain ⟨D,hD,_htrace,hpair,hcomp⟩ :=
    steps.exists_finite_disjoint_closedDisks_with_local_extensions S J hJcover hJJordan hJdis
      hboundary hL K.nodup_toList
  have hboundaryK : (⋃ C ∈ K.toList, C) = {x : closure S | x.val ∈ frontier S} := by
    simpa only [Finset.mem_toList] using hcover
  rw [hboundaryK] at hcomp
  have hclosed : IsClosed (⋃ A ∈ D, A) :=
    D.finite_toSet.isClosed_biUnion fun A hA => by
      obtain ⟨e,he,hrange,_hloc⟩ := hD A hA
      rw [← hrange]
      exact he.isClosed_range
  let ec := (steps.isClosedEmbedding.isEmbedding.homeomorphImage
    ({x : closure S | x.val ∈ frontier S}ᶜ)).trans (Homeomorph.setCongr hcomp)
  let ei : {x : closure S | x.val ∉ frontier S} ≃ₜ S :=
    closedCoreFrontierComplementHomeomorph S hS
  exact ⟨D,hD,hpair,hclosed.isOpen_compl,⟨ei.symm.trans ec⟩⟩

end MCWDClassification
#print axioms MCWDClassification.exists_disjoint_caps_with_local_extensions_and_original_interior
