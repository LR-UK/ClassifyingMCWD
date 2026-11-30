module
public import MCWDClassification.SurfacePrescribedCapDisplacement

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- A prescribed cap lies wholly in a surface chart. Shrink it into its
interior chart, then pull that chart back along the ambient homeomorphism.
The chart can be restricted to any given open cap neighbourhood. -/
theorem exists_whole_cap_chart_of_prescribed_local_extensions
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    (e : closedBall (0 : ℂ) 1 → S) (he : Continuous e) (hinj : Injective e)
    (hLocal : HasPrescribedDiskLocalExtensions e)
    {W : Set S} (hW : IsOpen W) (heW : range e ⊆ W) :
    ∃ q : OpenPartialHomeomorph S ℂ, range e ⊆ q.source ∧
      q.source ⊆ W ∧ IsClosedTopologicalDisc (q '' range e) := by
  obtain ⟨s,_hs0,hs1,G,_hGc,_hGci,_hG0,_hsupport,hGimage⟩ :=
    exists_isotopy_shrink_closedDisk_of_local_extensions e he hinj hLocal hW heW
  obtain ⟨κ,hκ,hκe⟩ :=
    exists_openPartialHomeomorph_ball_of_complex_closedBall_embedding e he hinj
  have hGt : G 1 '' range e ⊆ κ.target := by
    rw [hGimage]
    rintro x ⟨v,hv,rfl⟩
    have hvb : v.val ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hv.trans_lt hs1)
    rw [← hκe v hvb]
    exact κ.map_source (by rwa [hκ])
  let η := (G 1).toOpenPartialHomeomorph.trans κ.symm
  have heη : range e ⊆ η.source := by
    intro x hx
    exact ⟨mem_univ _,hGt ⟨x,hx,rfl⟩⟩
  let q := η.restrOpen W hW
  have heq : range e ⊆ q.source := fun x hx => ⟨heη hx,heW hx⟩
  exact ⟨q,heq,fun _ hx => hx.2,
    isClosedTopologicalDisc_chart_image_of_embedding e he hinj q heq⟩

end MCWDClassification
#print axioms MCWDClassification.exists_whole_cap_chart_of_prescribed_local_extensions
