module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SimplexCornerChart; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceSimplexCornerExtensionPort
public import MCWDClassification.SurfaceSimplexCornerChartPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLHomeomorphOn_extension_simplex_vertex_star_of_chart {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {f : E → F} {Q : Set F}
    (hf : IsPLHomeomorphOn f (starComplex (simplexBoundary T hT) a).space Q)
    {g : F → F} (hg : IsPLHomeomorphOn g Q Q)
    (hfix : ∀ x ∈ (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space, g (f x) = f x)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      EqOn h (Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ∘ g ∘ f)
        (starComplex (simplexBoundary T hT) a).space ∧
      EqOn h id (convexHull ℝ ((T.erase a : Finset E) : Set E)) ∧ EqOn h id Uᶜ ∧
      ∀ D : Set E, D ⊆ (simplexBoundary T hT).space →
        h '' D = Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ''
          (g '' (f '' (D ∩ (starComplex (simplexBoundary T hT) a).space))) ∪
            (D \ (starComplex (simplexBoundary T hT) a).space) := by
  have hBL : (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space ⊆
      (starComplex (simplexBoundary T hT) a).space := by
    rw [← simplexAvoiding_erase_eq_starComplex T hT ha]
    exact space_mono_of_faces_subset (simplexBoundary_erase_faces_subset_simplexAvoiding T hT a)
  have hconj := (hf.trans hg).trans hf.symm
  have hconjfix : EqOn
      (Function.invFunOn f (starComplex (simplexBoundary T hT) a).space ∘ g ∘ f) id
      (simplexBoundary (T.erase a)
        (affineIndependent_of_subset hT (Finset.erase_subset a T))).space := by
    intro x hx
    change Function.invFunOn f (starComplex (simplexBoundary T hT) a).space (g (f x)) = x
    rw [hfix x hx]
    exact hf.bijOn.invOn_invFunOn.1 (hBL hx)
  obtain ⟨h, hh, hC, hhf, hhF, hhU⟩ :=
    exists_isPLHomeomorphOn_extension_simplex_vertex_star_fixing_opposite_face
      T hT hcard hspan ha hconj hconjfix hU hTU
  refine ⟨h, hh, hC, hhf, hhF, hhU, ?_⟩
  intro D hD
  let L := (starComplex (simplexBoundary T hT) a).space
  have hleft : h '' (D ∩ L) = Function.invFunOn f L '' (g '' (f '' (D ∩ L))) := by
    rw [(hhf.mono inter_subset_right).image_eq]
    simp only [image_image, Function.comp_def, L]
  have hrightfix : EqOn h id (D \ L) := by
    intro x hx
    apply hhF
    have hxB := hD hx.1
    rw [simplexBoundary_space_eq_starComplex_union_opposite_face T hT hcard ha] at hxB
    exact hxB.resolve_left hx.2
  have hright : h '' (D \ L) = D \ L := by rw [hrightfix.image_eq, image_id]
  calc
    h '' D = h '' ((D ∩ L) ∪ (D \ L)) :=
      congrArg (Set.image h) (inter_union_sdiff D L).symm
    _ = _ := by rw [image_union, hleft, hright]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_extension_simplex_vertex_star_of_chart
