module
public import MCWDClassification.SurfaceFiniteBoundaryCircleSeamCharts
public import MCWDClassification.SurfaceAttachmentInteriorCharts
public import MCWDClassification.SurfaceFiniteAttachmentSeparation
public import Mathlib.Data.List.Nodup

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

set_option backward.isDefEq.respectTransparency false in
/-- At every actual finite stage, planar charts exist at the original
interior, at every filled original boundary circle, and at every new
point outside the original embedded core. Unfilled boundary circles
are not silently treated as interior points. -/
theorem point_charts_on_partial_boundary_filling
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = frontier S)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {Y : TopCat} {i : TopCat.of (closure S) ⟶ Y} {L : List (Set (closure S))}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) Y i L)
    (hL : ∀ D ∈ L, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E)
    (hN : L.Nodup) :
    (∀ x : closure S, (x.val ∈ S ∨ ∃ D ∈ L, x ∈ D) →
      ∃ e : OpenPartialHomeomorph Y ℂ, i x ∈ e.source) ∧
    (∀ y : Y, y ∉ range i →
      ∃ e : OpenPartialHomeomorph Y ℂ, y ∈ e.source) := by
  revert hL hN
  induction steps with
  | nil =>
    intro _ _
    constructor
    · intro x hx
      rcases hx with hx | ⟨D,hD,_⟩
      · exact exists_chart_at_core_interior S hS x hx
      · simp at hD
    · intro y hy
      exact (hy ⟨y,rfl⟩).elim
  | @snoc P i L previous C g hg himage ih =>
    intro hL hN
    let : T2Space P := previous.t2Space
    have hi := previous.isClosedEmbedding
    have hLp : ∀ D ∈ L, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E := by
      intro D hD
      exact hL D (List.mem_append.mpr (Or.inl hD))
    have hp := ih hLp hN.of_append_left
    have hnot : C ∉ L := List.disjoint_singleton.mp hN.disjoint
    obtain ⟨E,hE,hCE⟩ := hL C (by simp)
    have hprior : ∀ D ∈ L, ∃ F ∈ J, E ≠ F ∧ D = (Subtype.val : closure S → X) ⁻¹' F := by
      intro D hD
      obtain ⟨F,hF,hDF⟩ := hLp D hD
      refine ⟨F,hF,?_,hDF⟩
      intro hEF
      apply hnot
      have hDC : D = C := hDF.trans
        ((congrArg (fun A => (Subtype.val : closure S → X) ⁻¹' A) hEF).symm.trans hCE.symm)
      exact hDC ▸ hD
    have himageE : range g = i '' ((Subtype.val : closure S → X) ⁻¹' E) :=
      himage.trans (congrArg (Set.image i) hCE)
    constructor
    · intro x hx
      by_cases hxC : x ∈ C
      · have hxE : x.val ∈ E := (Set.ext_iff.mp hCE x).mp hxC
        exact exists_chart_at_new_finite_boundary_circle S J hcover hJordan hdis hboundary
          E hE P i L previous hprior g hg himageE x hxE
      · have hxprev : x.val ∈ S ∨ ∃ D ∈ L, x ∈ D := by
          rcases hx with hxS | ⟨D,hD,hxD⟩
          · exact Or.inl hxS
          · rcases List.mem_append.mp hD with hDp | hDc
            · exact Or.inr ⟨D,hDp,hxD⟩
            · have hDC : D = C := by simpa only [List.mem_singleton] using hDc
              exact (hxC (hDC ▸ hxD)).elim
        have hxg : i x ∉ range g := by
          intro h
          have hm : i x ∈ i '' C := himage ▸ h
          obtain ⟨z,hz,hzx⟩ := hm
          exact hxC ((hi.injective hzx) ▸ hz)
        obtain ⟨q,hq⟩ := hp.1 x hxprev
        exact exists_chart_after_attachment_away_from_circle P g hg (i x) hxg q hq
    · intro y hy
      rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective
        (attachSurfaceTriangle_isPushout P g) y with ⟨d,rfl⟩ | ⟨z,rfl⟩
      · by_cases hd : d ∈ range (boundaryι (I := Fin 3))
        · obtain ⟨t,rfl⟩ := hd
          have hgt : g t ∈ i '' C := by
            rw [← himage]
            exact ⟨t,rfl⟩
          obtain ⟨x,_,hxi⟩ := hgt
          have hw := ConcreteCategory.congr_hom (attachSurfaceTriangle_isPushout P g).w t
          apply False.elim
          apply hy
          refine ⟨x,?_⟩
          change pushout.inr boundaryι g (i x) = pushout.inl boundaryι g (boundaryι t)
          exact (congrArg (pushout.inr boundaryι g) hxi).trans hw.symm
        · exact exists_chart_at_attached_disk_interior P g d hd
      · have hz : z ∉ range i := by
          rintro ⟨x,rfl⟩
          exact hy ⟨x,rfl⟩
        have hzg : z ∉ range g := by
          intro h
          have hm : z ∈ i '' C := himage ▸ h
          obtain ⟨x,_,hxz⟩ := hm
          exact hz ⟨x,hxz⟩
        obtain ⟨q,hq⟩ := hp.2 z hz
        exact exists_chart_after_attachment_away_from_circle P g hg z hzg q hq

end MCWDClassification
#print axioms MCWDClassification.point_charts_on_partial_boundary_filling
