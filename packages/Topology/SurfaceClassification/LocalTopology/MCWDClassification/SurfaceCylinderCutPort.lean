module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original CylinderCut; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceCylindricalDiagramPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E × ℝ → F} {P : Set E} {S : Set F} (h : IsCylindricalDiagram f P S)
include h

theorem injOn_strip {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 0 < a ∨ b < 1) :
    InjOn f (P ×ˢ Icc a b) := by
  intro x hx y hy hxy
  rcases h.eq_or_endpoints x ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩
    y ⟨hy.1, ha.trans hy.2.1, hy.2.2.trans hb⟩ hxy with heq | hends | hends
  · exact heq
  · rcases hab with ha | hb
    · exfalso
      linarith [hx.2.1, hends.1]
    · exfalso
      linarith [hy.2.2, hends.2]
  · rcases hab with ha | hb
    · exfalso
      linarith [hy.2.1, hends.2]
    · exfalso
      linarith [hx.2.2, hends.1]

theorem isPLHomeomorphOn_strip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hP : IsPolyhedron P)
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : 0 < a ∨ b < 1) :
    IsPLHomeomorphOn f (P ×ˢ Icc a b) (f '' (P ×ˢ Icc a b)) := by
  have hpoly := hP.prod (isHPolytope_Icc (a := a) (b := b)).isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    (h.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly
      (fun _ hx => ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩))
    (h.injOn_strip ha hb hab).bijOn_image

theorem image_strip_union {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    f '' (P ×ˢ Icc 0 a) ∪ f '' (P ×ˢ Icc a 1) = S := by
  rw [← image_union, ← h.image_eq]
  congr 1
  ext x
  simp only [mem_union, mem_prod, mem_Icc]
  constructor
  · rintro (⟨hx, h0, hxa⟩ | ⟨hx, hax, h1⟩)
    · exact ⟨hx, h0, hxa.trans ha.2⟩
    · exact ⟨hx, ha.1.trans hax, h1⟩
  · rintro ⟨hx, h0, h1⟩
    rcases le_total x.2 a with hxa | hax
    · exact Or.inl ⟨hx, h0, hxa⟩
    · exact Or.inr ⟨hx, hax, h1⟩

end DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram.injOn_strip
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram.isPLHomeomorphOn_strip
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram.image_strip_union
