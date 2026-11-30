module
public import MCWDClassification.SurfaceSeamRectangleModels
public import MCWDClassification.SurfaceBoundaryCircleAngularCoordinates
public import MCWDClassification.SurfacePushoutPlanarCharts
public import MCWDClassification.SurfaceSeamExactCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

set_option backward.isDefEq.respectTransparency false in
/-- Retain the exact disk-side values and source preimage of the actual
cap/core seam chart. This is the existing matching construction with its
coordinate data exported for comparison across the prescribed cap rim. -/
theorem exists_exact_chart_at_actual_triangle_seam
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S C : Set X) (hCf : C ⊆ frontier S) (j : Circle ≃ₜ C)
    (q : OpenPartialHomeomorph X ℂ)
    (hS : ∀ x ∈ q.source, x ∈ S ↔ 0 < (q x).re)
    (ang : OpenPartialHomeomorph Circle ℝ)
    (has : ang.source = boundaryCircleAngularPatch C j q ang.target)
    (hav : ∀ t ∈ ang.source, ang t = (q (j t).val).im)
    (a : ℝ) (ha : 0 < a)
    (hrect : surfaceSeamRectangle ang.target a ⊆ q.target)
    (Y : TopCat) [T2Space Y] (i : TopCat.of (closure S) ⟶ Y)
    (hi : IsClosedEmbedding i)
    (hopen : IsOpen (i '' coreHalfRectanglePatch S q ang.target a))
    (g : TopCat.of (boundary (Fin 3)) ⟶ Y)
    (hmap : ∀ p : boundary (Fin 3), g p =
      i ⟨(j (surfaceTriangleBoundaryCircleHomeomorph p)).val,
        frontier_subset_closure (hCf (j (surfaceTriangleBoundaryCircleHomeomorph p)).property)⟩)
    (p : boundary (Fin 3)) (hp : surfaceTriangleBoundaryCircleHomeomorph p ∈ ang.source) :
    ∃ e : OpenPartialHomeomorph (attachSurfaceTriangle Y g) ℂ,
      pushout.inr boundaryι g (g p) ∈ e.source ∧
      e.source = (pushout.inl boundaryι g) '' triangleArcPatch ang ∪
        (pushout.inr boundaryι g) '' (i '' coreHalfRectanglePatch S q ang.target a) ∧
      e.target = surfaceSeamRectangle ang.target a ∧
      (pushout.inl boundaryι g) ⁻¹' e.source = triangleArcPatch ang ∧
      ∀ d : triangleArcPatch ang,
        e (pushout.inl boundaryι g d.val) =
          (triangleArcScaledHalfStripHomeomorph ang a ha d).val := by
  let B : boundary (Fin 3) → closure S := fun t =>
    ⟨(j (surfaceTriangleBoundaryCircleHomeomorph t)).val,
      frontier_subset_closure (hCf (j (surfaceTriangleBoundaryCircleHomeomorph t)).property)⟩
  have hg : Injective g := by
    intro t u htu
    apply surfaceTriangleBoundaryCircleHomeomorph.injective
    apply j.injective
    apply Subtype.ext
    exact congrArg (fun z : closure S => z.val) (hi.injective
      ((hmap t).symm.trans (htu.trans (hmap u))))
  let V := coreHalfRectanglePatch S q ang.target a
  let U := triangleArcPatch ang
  let vi : V ≃ₜ (i '' V) := hi.isEmbedding.homeomorphImage V
  let cap := triangleArcScaledHalfStripHomeomorph ang a ha
  have hupper : {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ ang.target} ⊆ q.target := by
    intro z hz
    exact hrect ⟨lt_of_lt_of_le (neg_neg_of_pos ha) hz.1,hz.2⟩
  let core := coreHalfRectangleHomeomorph S q ang.target a hS hupper
  let cD := cap.trans (lowerHalfStripRectangleHomeomorph ang.target a ha)
  let cX := vi.symm.trans (core.trans (upperHalfRectangleHomeomorph ang.target a ha))
  have hBsrc (t : boundary (Fin 3)) (ht : surfaceTriangleBoundaryCircleHomeomorph t ∈ ang.source) :
      (B t).val ∈ q.source ∧ (q (B t).val).im ∈ ang.target := by
    have ht' : surfaceTriangleBoundaryCircleHomeomorph t ∈
        boundaryCircleAngularPatch C j q ang.target := by
      rw [← has]
      exact ht
    exact ht' 
  have hBzero (t : boundary (Fin 3)) (ht : (B t).val ∈ q.source) :
      (q (B t).val).re = 0 :=
    (closure_frontier_of_local_right_halfplane q S hS _ ht).2.mp
      (hCf (j (surfaceTriangleBoundaryCircleHomeomorph t)).property)
  have hbound (t : boundary (Fin 3)) (ht : t.val ∈ U) :
      (cap ⟨t.val,ht⟩).val = q (B t).val := by
    have hang := (boundary_mem_triangleArcPatch_iff ang t).mp ht
    have hsrc := hBsrc t hang
    change (triangleArcScaledHalfStripHomeomorph ang a ha ⟨t.val,ht⟩).val = _
    rw [triangleArcScaledHalfStripHomeomorph_boundary ang a ha t hang,hav _ hang]
    exact Complex.ext (hBzero t hsrc.1).symm rfl
  have hm : boundaryι ⁻¹' U = g ⁻¹' (i '' V) := by
    ext t
    change t.val ∈ U ↔ g t ∈ i '' V
    constructor
    · intro ht
      have hs := hBsrc t ((boundary_mem_triangleArcPatch_iff ang t).mp ht)
      have htV : B t ∈ V :=
        ⟨hs.1,by rw [hBzero t hs.1]; exact ha,hs.2⟩
      exact ⟨B t,htV,(hmap t).symm⟩
    · rintro ⟨x,hx,hxg⟩
      have hxB : x = B t := hi.injective (hxg.trans (hmap t))
      have hx' : B t ∈ V := hxB ▸ hx
      apply (boundary_mem_triangleArcPatch_iff ang t).mpr
      rw [has]
      exact ⟨hx'.1,hx'.2.2⟩
  have hfor : ∀ d : U, ∀ x : (i '' V : Set Y),
      pushout.inl boundaryι g d.val = pushout.inr boundaryι g x.val →
        (cD d : surfaceSeamRectangle ang.target a) = cX x := by
    intro d x hdx
    obtain ⟨t,htd,htx⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff
        (attachSurfaceTriangle_isPushout Y g) isClosedEmbedding_boundaryι.injective d.val x.val).mp hdx
    change t.val = d.val at htd
    let xo := vi.symm x
    have hxo : i xo.val = x.val := congrArg Subtype.val (vi.apply_symm_apply x)
    have hBx : B t = xo.val := hi.injective ((hmap t).symm.trans (htx.trans hxo.symm))
    have htU : t.val ∈ U := htd.symm ▸ d.property
    have hd : d = ⟨t.val,htU⟩ := Subtype.ext htd.symm
    apply Subtype.ext
    change (cap d).val = q xo.val.val
    rw [hd,hbound t htU]
    exact congrArg q (congrArg Subtype.val hBx)
  have hback : ∀ d : U, ∀ x : (i '' V : Set Y),
      (cD d : surfaceSeamRectangle ang.target a) = cX x →
        pushout.inl boundaryι g d.val = pushout.inr boundaryι g x.val := by
    intro d x hdx
    let xo := vi.symm x
    have hxo : i xo.val = x.val := congrArg Subtype.val (vi.apply_symm_apply x)
    have he : (cap d).val = q xo.val.val := congrArg Subtype.val hdx
    have hpos : 0 ≤ (q xo.val.val).re :=
      (closure_frontier_of_local_right_halfplane q S hS _ xo.property.1).1.mp xo.val.property
    have hzero : (cap d).val.re = 0 := le_antisymm
      (cap d).property.2.1 (by rw [he]; exact hpos)
    have hdB := (triangleArcScaledHalfStripHomeomorph_re_eq_zero_iff ang a ha d).mp hzero
    let t : boundary (Fin 3) := ⟨d.val,hdB⟩
    have hang : surfaceTriangleBoundaryCircleHomeomorph t ∈ ang.source :=
      (boundary_mem_triangleArcPatch_iff ang t).mp d.property
    have hsrc := hBsrc t hang
    have heq : q (B t).val = q xo.val.val := (hbound t d.property).symm.trans he
    have hBx : B t = xo.val :=
      Subtype.ext (q.injOn hsrc.1 xo.property.1 heq)
    have htx : g t = x.val := (hmap t).trans ((congrArg i hBx).trans hxo)
    have hw := ConcreteCategory.congr_hom (attachSurfaceTriangle_isPushout Y g).w t
    change pushout.inl boundaryι g t.val = pushout.inr boundaryι g (g t) at hw
    exact hw.trans (congrArg (pushout.inr boundaryι g) htx)
  have hTD : IsClosed {z : surfaceSeamRectangle ang.target a | z.val.re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have hTX : IsClosed {z : surfaceSeamRectangle ang.target a | 0 ≤ z.val.re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hpV : g p ∈ i '' V := (Set.ext_iff.mp hm p).mp
    ((boundary_mem_triangleArcPatch_iff ang p).mpr hp)
  obtain ⟨e,heS,heT,hepre,heval⟩ :=
    SurfacePushoutPatch.exists_planar_chart_with_exact_disk_coordinate
      (attachSurfaceTriangle_isPushout Y g) isClosedEmbedding_boundaryι.injective hg
      (attachSurfaceTriangle_disk_isClosedEmbedding Y g hg)
      (attachSurfaceTriangle_core_isClosedEmbedding Y g)
      U (i '' V) hm (isOpen_triangleArcPatch ang) hopen
      (surfaceSeamRectangle ang.target a) (isOpen_surfaceSeamRectangle ang.target ang.open_target a)
      _ _ hTD hTX (surfaceSeamRectangle_halves_cover ang.target a) cD cX hfor hback
      (pushout.inr boundaryι g (g p)) (Or.inr ⟨g p,hpV,rfl⟩)
  refine ⟨e,?_,heS,heT,hepre,?_⟩
  · rw [heS]
    exact Or.inr ⟨g p,hpV,rfl⟩
  · intro d
    exact heval d

end MCWDClassification
#print axioms MCWDClassification.exists_exact_chart_at_actual_triangle_seam
