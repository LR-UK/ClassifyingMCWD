module
public import MCWDClassification.SurfaceCapOrientationCoverGeometry
public import MCWDClassification.SurfaceFilledCoreLocalExtensions

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification

/-- The same actual labelled filling admits an open cover by its
original interior and pairwise disjoint charted cap patches whose
interior overlaps are preconnected. This exports geometric inputs for
orientation gluing, not an assumed orientation. -/
theorem exists_orientation_cover_geometry_for_actual_filling
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} [T2Space P] [ChartedSpace ℂ P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList) :
    ∃ D : Finset (Set P),
      (∀ A ∈ D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
        IsClosedEmbedding e ∧ range e = A ∧ HasPrescribedDiskLocalExtensions e) ∧
      Nonempty (S ≃ₜ ↥((⋃ A ∈ D, A)ᶜ)) ∧
      let U := (⋃ A ∈ D, A)ᶜ
      IsOpen U ∧ ∃ N : D → Set P,
        (∀ a, IsOpen (N a)) ∧ (∀ a, a.val ⊆ N a) ∧
        (Pairwise fun a b => Disjoint (N a) (N b)) ∧
        (∀ a, ∃ q : OpenPartialHomeomorph P ℂ,
          N a ⊆ q.source ∧ IsPreconnected (N a ∩ U)) ∧
        U ∪ (⋃ a, N a) = univ := by
  classical
  obtain ⟨D,hD,hpair,_hU,heI⟩ :=
    exists_disjoint_caps_with_local_extensions_and_original_interior
      S hS K hcover hJordan hdis hboundary steps
  let A : D → Set P := fun a => a.val
  have hcap : ∀ a : D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
      IsClosedEmbedding e ∧ range e = A a ∧ HasPrescribedDiskLocalExtensions e :=
    fun a => hD a.val a.property
  have hAd : Pairwise fun a b : D => Disjoint (A a) (A b) := by
    intro a b hab
    exact hpair a.val a.property b.val b.property (fun heq => hab (Subtype.ext heq))
  have hu : (⋃ a : D, A a) = ⋃ A ∈ D, A := by
    ext x
    simp only [A,mem_iUnion,Subtype.exists]
  have hc := exists_charted_cap_cover_with_preconnected_interior_overlaps A hcap hAd
  rw [hu] at hc
  exact ⟨D,hD,heI,hc⟩

end MCWDClassification
#print axioms MCWDClassification.exists_orientation_cover_geometry_for_actual_filling
