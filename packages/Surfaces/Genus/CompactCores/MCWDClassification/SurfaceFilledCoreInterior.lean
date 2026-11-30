module
public import MCWDClassification.SurfaceFiniteCapComplement

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification

/-- The closure of an open set with its original geometric frontier
removed is the original open set, with its subspace topology. -/
def closedCoreFrontierComplementHomeomorph
    {X : Type*} [TopologicalSpace X] (S : Set X) (hS : IsOpen S) :
    {x : closure S | x.val ∉ frontier S} ≃ₜ S := by
  have hmem (x : closure S) : x.val ∉ frontier S ↔ x.val ∈ S := by
    simp only [frontier,mem_sdiff,hS.interior_eq,x.property,true_and,not_not]
  exact {
    toFun := fun x => ⟨x.val.val,(hmem x.val).mp x.property⟩
    invFun := fun x => ⟨⟨x.val,subset_closure x.property⟩,
      (hmem ⟨x.val,subset_closure x.property⟩).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- For the actual filling of all original boundary circles, the finite
embedded closed disks are pairwise disjoint, and their open complement
is homeomorphic to the original open surface domain. The genus comparison
still needs an independent justification; it is not a premise here. -/
theorem exists_finite_disjoint_caps_with_open_original_interior
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hS : IsOpen S) (K : Finset (Set (closure S)))
    (hcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S})
    (hdis : ∀ C ∈ K, ∀ E ∈ K, C ≠ E → Disjoint C E)
    {P : TopCat} {i : TopCat.of (closure S) ⟶ P}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList) :
    ∃ D : Finset (Set P),
      (∀ A ∈ D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
        IsClosedEmbedding e ∧ range e = A) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      IsOpen ((⋃ A ∈ D, A)ᶜ) ∧ Nonempty (S ≃ₜ ↥((⋃ A ∈ D, A)ᶜ)) := by
  classical
  have hdisL : ∀ C ∈ K.toList, ∀ E ∈ K.toList, C ≠ E → Disjoint C E := by
    intro C hC E hE hCE
    exact hdis C (by simpa using hC) E (by simpa using hE) hCE
  obtain ⟨D,hD,_htrace,hpair,hcomp⟩ :=
    steps.exists_finite_disjoint_closedDisks_complement K.nodup_toList hdisL
  have hboundary : (⋃ C ∈ K.toList, C) = {x : closure S | x.val ∈ frontier S} := by
    simpa only [Finset.mem_toList] using hcover
  rw [hboundary] at hcomp
  have hclosed : IsClosed (⋃ A ∈ D, A) :=
    D.finite_toSet.isClosed_biUnion fun A hA => by
      obtain ⟨e,he,rfl⟩ := hD A hA
      exact he.isClosed_range
  let ec := (steps.isClosedEmbedding.isEmbedding.homeomorphImage
    ({x : closure S | x.val ∈ frontier S}ᶜ)).trans (Homeomorph.setCongr hcomp)
  let ei : {x : closure S | x.val ∉ frontier S} ≃ₜ S :=
    closedCoreFrontierComplementHomeomorph S hS
  exact ⟨D,hD,hpair,hclosed.isOpen_compl,⟨ei.symm.trans ec⟩⟩

end MCWDClassification
#print axioms MCWDClassification.closedCoreFrontierComplementHomeomorph
#print axioms MCWDClassification.exists_finite_disjoint_caps_with_open_original_interior
