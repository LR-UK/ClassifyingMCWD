module
public import MCWDClassification.SurfaceGenusZeroCappingComparison
public import MCWDClassification.SurfaceFilledCoreLocalExtensions

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification

/-- The actual labelled finite filling of a bordered core retains the
separating-circle genus-zero property of its original open interior.
The cap family and local rim extensions are constructed from the
recorded boundary circles and the actual attachment chain. -/
theorem actual_finite_filling_genusZero_of_open_interior_genusZero
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} [T2Space P] [ChartedSpace ℂ P]
    {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList)
    (hgenus : SurfaceGenusZero S) : SurfaceGenusZero P := by
  classical
  obtain ⟨D,hD,hpair,_hopen,⟨eI⟩⟩ :=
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
  have hcomp : SurfaceGenusZero ↥((⋃ a : D, A a)ᶜ) := by
    rw [hu]
    exact hgenus.of_homeomorph eI
  exact surfaceGenusZero_of_finite_prescribed_cap_complement A hcap hAd hcomp

end MCWDClassification
#print axioms MCWDClassification.actual_finite_filling_genusZero_of_open_interior_genusZero
