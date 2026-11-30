module
public import MCWDClassification.BlaschkeModelComplementaryHoles
public import MCWDClassification.ClosedDiscRegularity

@[expose] public section
open Set Metric
namespace MCWDClassification.ModelInfiniteHoleData

/-- The actual deleted domains are regular open. No interior point of a
closed deleted disc is added by taking closure, and regular closedness of
each disc also excludes its boundary from the interior of that closure. -/
theorem interior_closure_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    interior (closure (D.domain n)) = D.domain n := by
  apply Subset.antisymm ?_ ((D.isOpen_domain n).subset_interior_iff.mpr subset_closure)
  intro z hz
  have hcl : closure (D.domain n) ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal ((D.domain_subset_disc n).trans ball_subset_closedBall) isClosed_closedBall
  have hzD : z ∈ ball (0 : ℂ) 1 := by
    have H := interior_mono hcl hz
    rwa [interior_closedBall (x := (0 : ℂ)) (r := 1) (by norm_num)] at H
  by_contra hzU
  have hzdeleted : z ∈ stageDeletedUnion (fun k m => (D.holes k m).support) n := by
    by_contra h
    exact hzU ⟨hzD, h⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp hzdeleted
  obtain ⟨hnm, hzm⟩ := mem_iUnion.mp hm
  obtain ⟨A, hA, hzA⟩ := (D.holes n m).mem_support z |>.mp hzm
  have hAde : A ∈ D.deletedHoles n := ⟨m, hnm, hA⟩
  have hsub : D.domain n ⊆ (interior A)ᶜ := by
    intro w hw hwi
    exact D.deletedHole_subset_compl_domain hAde (interior_subset hwi) hw
  have hclsub : closure (D.domain n) ⊆ (interior A)ᶜ :=
    closure_minimal hsub isOpen_interior.isClosed_compl
  have hzout := interior_mono hclsub hz
  rw [(D.deletedHole_disc hAde).interior_compl_interior] at hzout
  exact hzout hzA

/-- The compact set used in Theorem 1.6 has precisely the intended open
domain as its interior. -/
theorem isCompact_closure_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    IsCompact (closure (D.domain n)) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ((D.domain_subset_disc n).trans ball_subset_closedBall) isClosed_closedBall)

end MCWDClassification.ModelInfiniteHoleData
