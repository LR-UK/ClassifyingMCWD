module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original CylindricalDiagram; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceProductCoordinatesPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure IsCylindricalDiagram (f : E × ℝ → F) (P : Set E) (S : Set F) : Prop where
  isPiecewiseAffineOn : IsPiecewiseAffineOn f (P ×ˢ Icc 0 1)
  image_eq : f '' (P ×ˢ Icc 0 1) = S
  image_top_eq_bottom : f '' (P ×ˢ {1}) = f '' (P ×ˢ {0})
  eq_or_endpoints : ∀ x ∈ P ×ˢ Icc 0 1, ∀ y ∈ P ×ˢ Icc 0 1, f x = f y →
    x = y ∨ (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0)

open Classical in
theorem isCylindricalDiagram_piecewise [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolyhedron P) {A B D₀ D₁ : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc 0 (1 / 2)) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (1 / 2) 1) B)
    (hf₀ : f '' (P ×ˢ {0}) = D₀) (hg₁ : g '' (P ×ˢ {1}) = D₀)
    (hfm : f '' (P ×ˢ {1 / 2}) = D₁)
    (hfg : EqOn f g (P ×ˢ {1 / 2})) (hinter : A ∩ B = D₀ ∪ D₁) :
    IsCylindricalDiagram ((P ×ˢ Icc 0 (1 / 2)).piecewise f g) P (A ∪ B) := by
  classical
  let Q₀ := P ×ˢ Icc (0 : ℝ) (1 / 2)
  let Q₁ := P ×ˢ Icc (1 / 2 : ℝ) 1
  let φ := Q₀.piecewise f g
  have hcover : Q₀ ∪ Q₁ = P ×ˢ Icc 0 1 := by
    ext x
    simp only [Q₀, Q₁, mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (⟨hx, h0, hm⟩ | ⟨hx, hm, h1⟩)
      · exact ⟨hx, h0, by linarith⟩
      · exact ⟨hx, by linarith, h1⟩
    · rintro ⟨hx, h0, h1⟩
      by_cases hm : x.2 ≤ 1 / 2
      · exact Or.inl ⟨hx, h0, hm⟩
      · exact Or.inr ⟨hx, by linarith, h1⟩
  have hφf : EqOn φ f Q₀ := Q₀.piecewise_eqOn f g
  have hφg : EqOn φ g Q₁ := by
    intro x hx
    by_cases hx₀ : x ∈ Q₀
    · exact (hφf hx₀).trans (hfg ⟨hx.1, le_antisymm hx₀.2.2 hx.2.1⟩)
    · exact Q₀.piecewise_eq_of_notMem f g hx₀
  have hzero : P ×ˢ {0} ⊆ Q₀ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hone : P ×ˢ {1} ⊆ Q₁ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hmid₀ : P ×ˢ {1 / 2} ⊆ Q₀ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hmid₁ : P ×ˢ {1 / 2} ⊆ Q₁ := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hcross {x y : E × ℝ} (hx : x ∈ Q₀) (hy : y ∈ Q₁) (hxy : f x = g y) :
      x = y ∨ (x.2 = 0 ∧ y.2 = 1) := by
    have hxI : f x ∈ D₀ ∪ D₁ := hinter ▸ ⟨hf.bijOn.mapsTo hx, hxy.symm ▸ hg.bijOn.mapsTo hy⟩
    rcases hxI with hxD | hxD
    · obtain ⟨u, hu, huf⟩ := hf₀.symm ▸ hxD
      obtain ⟨v, hv, hvg⟩ := hg₁.symm ▸ hxD
      have hux := hf.bijOn.injOn (hzero hu) hx huf
      have hvy := hg.bijOn.injOn (hone hv) hy (hvg.trans hxy)
      exact Or.inr ⟨(congrArg Prod.snd hux).symm.trans hu.2,
        (congrArg Prod.snd hvy).symm.trans hv.2⟩
    · obtain ⟨z, hz, hzf⟩ := hfm.symm ▸ hxD
      have hzx := hf.bijOn.injOn (hmid₀ hz) hx hzf
      have hzy := hg.bijOn.injOn (hmid₁ hz) hy ((hfg hz).symm.trans (hzf.trans hxy))
      exact Or.inl (hzx.symm.trans hzy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcover]
    exact (hf.isPiecewiseAffineOn.congr hφf).union_of_isClosed
      (hg.isPiecewiseAffineOn.congr hφg) (hP.isClosed.prod isClosed_Icc) (hP.isClosed.prod
          isClosed_Icc)
  · rw [← hcover, image_union, hφf.image_eq, hφg.image_eq, hf.image_eq, hg.image_eq]
  · exact ((hφg.mono hone).image_eq.trans hg₁).trans ((hφf.mono hzero).image_eq.trans hf₀).symm
  · intro x hx y hy hxy
    change φ x = φ y at hxy
    rw [← hcover] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hφf hx, hφf hy] at hxy
      exact Or.inl (hf.bijOn.injOn hx hy hxy)
    · rw [hφf hx, hφg hy] at hxy
      exact (hcross hx hy hxy).imp_right Or.inl
    · rw [hφg hx, hφf hy] at hxy
      rcases hcross hy hx hxy.symm with heq | hend
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr ⟨hend.2, hend.1⟩)
    · rw [hφg hx, hφg hy] at hxy
      exact Or.inl (hg.bijOn.injOn hx hy hxy)

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCylindricalDiagram
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isCylindricalDiagram_piecewise
