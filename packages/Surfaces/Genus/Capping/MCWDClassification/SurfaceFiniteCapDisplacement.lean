module
public import MCWDClassification.SurfacePrescribedCapDisplacement
public import MCWDClassification.SurfaceFiniteCompactSeparation
public import MCWDClassification.SurfaceDisjointHomeomorphGluingPort

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Simultaneously displace the actual finite disjoint cap family from
a Jordan curve. Pairwise disjoint open neighbourhoods keep the individual
constructions independent, and the existing finite gluing theorem gives
one ambient homeomorphism. Each moved cap retains a whole-disc chart. -/
theorem exists_displacement_of_finite_prescribed_caps_from_jordanCurve
    {S I : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [Finite I]
    (A : I → Set S)
    (hcap : ∀ i, ∃ e : closedBall (0 : ℂ) 1 → S,
      IsClosedEmbedding e ∧ range e = A i ∧ HasPrescribedDiskLocalExtensions e)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (J : Set S) (hJ : TauCeti.IsJordanCurve J) :
    ∃ H : S ≃ₜ S, ∀ i,
      Disjoint (H '' A i) J ∧
      ∃ η : OpenPartialHomeomorph S ℂ, H '' A i ⊆ η.source ∧
        IsClosedTopologicalDisc (η '' (H '' A i)) := by
  classical
  let : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  choose e he hr hlocal using hcap
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    rw [← hr i]
    exact isCompact_range (he i).continuous
  obtain ⟨W,hW,hAW,hWd⟩ :=
    exists_pairwise_disjoint_open_neighborhoods_of_compact_family A hA hdis
  have hmove : ∀ i, ∃ F : S ≃ₜ S,
      Disjoint (F '' A i) J ∧
      (∃ η : OpenPartialHomeomorph S ℂ, F '' A i ⊆ η.source ∧
        IsClosedTopologicalDisc (η '' (F '' A i))) ∧ EqOn F id (W i)ᶜ := by
    intro i
    obtain ⟨F,hFd,hFchart,C,hC,hCW,hFfix⟩ :=
      exists_supported_displacement_of_prescribed_cap_from_jordanCurve
        (e i) (he i).continuous (he i).injective (hlocal i) (hW i)
        (by rw [hr i]; exact hAW i) J hJ
    refine ⟨F,?_,?_,?_⟩
    · simpa only [hr i] using hFd
    · simpa only [hr i] using hFchart
    · intro x hx
      exact hFfix (fun hc => hx (hCW hc))
  choose F hFd hFc hFfix using hmove
  obtain ⟨H,hH,_hHfix⟩ := Homeomorph.exists_gluing_of_pairwise_disjoint F W hFfix hWd
  refine ⟨H,fun i => ?_⟩
  have hi : H '' A i = F i '' A i :=
    image_congr (fun x hx => hH i (hAW i hx))
  rw [hi]
  exact ⟨hFd i,hFc i⟩

end MCWDClassification
#print axioms MCWDClassification.exists_displacement_of_finite_prescribed_caps_from_jordanCurve
