module
public import MCWDClassification.BlaschkeModelPartner
public import MCWDClassification.ConnectedClosedUnionComponents
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification

/-- An old compact hole and its second preimage are homeomorphic. Thus
being a closed topological disc is retained for the partner component. -/
theorem modelBlaschke_partner_hole_homeomorph
    {a : ℝ} (ha : |a| < 1) {A : Set ℂ} (hA : IsCompact A)
    (hAD : A ⊆ ball 0 1) :
    Nonempty (A ≃ₜ modelBlaschkePartner a '' A) := by
  let F : A → ℂ := fun x => modelBlaschkePartner a x
  have hF : Continuous F :=
    ((modelBlaschkePartner_analyticOnNhd ha).continuousOn.mono
      (hAD.trans ball_subset_closedBall)).domRestrict
  have hi : Injective F := by
    intro x y h
    apply Subtype.ext
    calc
      (x : ℂ) = modelBlaschkePartner a (modelBlaschkePartner a x) :=
        (modelBlaschkePartner_involutive ha (mem_ball_zero_iff.mp (hAD x.property))).symm
      _ = modelBlaschkePartner a (modelBlaschkePartner a y) := congrArg (modelBlaschkePartner a) h
      _ = (y : ℂ) := modelBlaschkePartner_involutive ha (mem_ball_zero_iff.mp (hAD y.property))
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hr : range F = modelBlaschkePartner a '' A := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨(hF.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The exact two connected components over one old connected compact hole.
The second component lies outside the inner disc by the preceding source
argument; these are genuine components, not only a two-set decomposition. -/
theorem modelBlaschke_old_hole_components
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : r < 1)
    (hi : InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r))
    (hc : (modelBlaschkeCritical a : ℂ) ∉ closedBall (0 : ℂ) r)
    {A : Set ℂ} (hA : IsCompact A) (hconn : IsConnected A)
    (hAR : A ⊆ closedBall 0 r) :
    (∀ x ∈ A, connectedComponentIn
      (ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' (modelBlaschkeEval a '' A)) x = A) ∧
    (∀ x ∈ modelBlaschkePartner a '' A, connectedComponentIn
      (ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' (modelBlaschkeEval a '' A)) x =
        modelBlaschkePartner a '' A) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hAD : A ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hAR hz)).trans_lt hr)
  have hJ : ContinuousOn (modelBlaschkePartner a) A :=
    (modelBlaschkePartner_analyticOnNhd haa).continuousOn.mono
      (hAD.trans ball_subset_closedBall)
  have hJA := hA.image_of_continuousOn hJ
  have hJconn := hconn.image (modelBlaschkePartner a) hJ
  have hdis : Disjoint A (modelBlaschkePartner a '' A) :=
    ((modelBlaschke_partner_image_disjoint_inner ha ha1 hr hi hc hAR).mono_right hAR).symm
  rw [modelBlaschke_preimage_image_eq haa hAD]
  constructor
  · intro x hx
    exact connectedComponentIn_union_disjoint_closed hA.isClosed hJA.isClosed
      hdis hconn.isPreconnected hx
  · intro x hx
    rw [union_comm]
    exact connectedComponentIn_union_disjoint_closed hJA.isClosed hA.isClosed
      hdis.symm hJconn.isPreconnected hx

end MCWDClassification
