module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original OrientableSurfaceEulerParity declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0. The original cap geometry is retained; its unused
orientation-extension conclusion and producer are omitted. The Euler
inequality uses this selected numerical cap endpoint. -/
public import MCWDClassification.SurfaceConeDiskPort
public import MCWDClassification.SurfaceBoundaryCappingPort
public import MCWDClassification.SurfaceSpanningTreesPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_closed_cap_pair
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRc : IsConnected R.space)
    {C₀ C₁ : Set E} (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁) (hdis : Disjoint C₀ C₁)
    (hbd : (boundaryComplex 2 R).space = C₀ ∪ C₁) :
    ∃ (P : Geometry.SimplicialComplex ℝ (E × ℝ)) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ eulerChar P = eulerChar R + 2 := by
  classical
  have hRpoly := isPolyhedron_space R
  obtain ⟨R', hR'fin, hR'space⟩ :=
    (isPolyhedron_prod_singleton hRpoly (0 : ℝ)).exists_simplicialComplex
  let _ : Finite R'.faces := hR'fin.to_subtype
  have hι : IsPLHomeomorphOn (fun x : E => (x, (0 : ℝ))) R.space R'.space := by
    rw [hR'space]
    exact hRpoly.isPLHomeomorphOn_prod_const 0
  have hR' : IsCombinatorialManifoldWithBoundary 2 R' := hR.of_isPLHomeomorphOn hι
  have hR'c : IsConnected R'.space := by
    rw [hR'space, prod_singleton]
    exact hRc.image _ (continuous_id.prodMk continuous_const).continuousOn
  have hR'χ : eulerChar R' = eulerChar R := (eulerChar_eq_of_isPLHomeomorphOn R R' hι).symm
  have hR'bd : (boundaryComplex 2 R').space = C₀ ×ˢ {0} ∪ C₁ ×ˢ {0} := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn (n := 1) R R' hR hι
    rw [prod_singleton, prod_singleton, ← image_union, ← hbd]
    convert h
  have hCR : C₀ ∪ C₁ ⊆ R.space := hbd ▸ boundaryComplex_space_subset 2 R
  have hR'0 : ∀ y ∈ R'.space, y.2 = 0 := by
    rw [hR'space]
    rintro y ⟨-, hy⟩
    exact hy
  obtain ⟨D₀, r₀, hr₀, hr₀b, hD₀⟩ := exists_cone_disk_of_isPLSphere_one hC₀
  obtain ⟨D₁', r₁', hr₁', hr₁'b, hD₁'⟩ := exists_cone_disk_of_isPLSphere_one hC₁
  let σ : E × ℝ →ᵃ[ℝ] E × ℝ :=
    ((LinearMap.id : E →ₗ[ℝ] E).prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
  have hσ (y : E × ℝ) : σ y = (y.1, -y.2) := rfl
  have hσinj : Function.Injective σ := by
    intro a b hab
    rw [hσ, hσ, Prod.mk.injEq, neg_inj] at hab
    exact Prod.ext hab.1 hab.2
  have hD₁'poly : IsPolyhedron D₁' := IsPLBall.isPolyhedron ⟨r₁', hr₁'⟩
  have hσD : IsPLHomeomorphOn σ D₁' (σ '' D₁') :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD₁'poly
      ((isPiecewiseAffineOn_of_affine σ isOpen_univ).mono_of_isPolyhedron hD₁'poly
        (subset_univ _)) hσinj.injOn.bijOn_image
  have hr₁ : IsPLHomeomorphOn (σ ∘ r₁') (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (σ '' D₁') := hr₁'.trans hσD
  have hr₁b : (σ ∘ r₁') '' stdSimplexBoundary 2 = C₁ ×ˢ {0} := by
    rw [image_comp, hr₁'b]
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hσ]
      exact ⟨hz.1, by rw [mem_singleton_iff.mp hz.2, neg_zero]; rfl⟩
    · intro y hy
      refine ⟨y, hy, ?_⟩
      rw [hσ]
      exact Prod.ext rfl (by rw [mem_singleton_iff.mp hy.2, neg_zero])
  have hD₁ : ∀ y ∈ σ '' D₁', y.2 ≤ 0 ∧ (y.2 = 0 → y ∈ C₁ ×ˢ ({0} : Set ℝ)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hD₁' z hz
    rw [hσ]
    refine ⟨neg_nonpos.mpr h1, fun h => ?_⟩
    have hz0 : z.2 = 0 := neg_eq_zero.mp h
    exact ⟨(h2 hz0).1, by rw [hz0, neg_zero]; rfl⟩
  have hdisD : Disjoint D₀ (σ '' D₁') := by
    rw [disjoint_left]
    intro y hy0 hy1
    obtain ⟨a0, b0⟩ := hD₀ y hy0
    obtain ⟨a1, b1⟩ := hD₁ y hy1
    have hy2 : y.2 = 0 := le_antisymm a1 a0
    exact disjoint_left.mp hdis (b0 hy2).1 (b1 hy2).1
  have hmeet₀ : R'.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyR, hyD⟩
      rw [hr₀b]
      exact (hD₀ y hyD).2 (hR'0 y hyR)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, hr₀.bijOn.mapsTo hx.1⟩
      have hmem : r₀ x ∈ C₀ ×ˢ ({0} : Set ℝ) := hr₀b ▸ mem_image_of_mem r₀ hx
      rw [hR'space]
      exact ⟨hCR (Or.inl hmem.1), hmem.2⟩
  have hmeet₁ : R'.space ∩ σ '' D₁' = (σ ∘ r₁') '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyR, hyD⟩
      rw [hr₁b]
      exact (hD₁ y hyD).2 (hR'0 y hyR)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, hr₁.bijOn.mapsTo hx.1⟩
      have hmem : (σ ∘ r₁') x ∈ C₁ ×ˢ ({0} : Set ℝ) := hr₁b ▸ mem_image_of_mem _ hx
      rw [hR'space]
      exact ⟨hCR (Or.inr hmem.1), hmem.2⟩
  have hboundary : (boundaryComplex 2 R').space =
      r₀ '' stdSimplexBoundary 2 ∪ (σ ∘ r₁') '' stdSimplexBoundary 2 := by
    rw [hR'bd, hr₀b, hr₁b]
  obtain ⟨P, hPfin, hP, hPc, hPχ, _hPspace⟩ :=
    hR'.exists_closed_of_disk_pair R' hR'c hr₀ hr₁ hdisD hmeet₀ hmeet₁ (by convert hboundary)
  let _ : Finite P.faces := hPfin.to_subtype
  exact ⟨P, hPfin, hP, hPc, by rw [hPχ, hR'χ]⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.eulerChar_nonpos_of_boundary_eq_union
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {C₀ C₁ : Set E} (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁) (hdis : Disjoint C₀ C₁)
    (hbd : (boundaryComplex 2 K).space = C₀ ∪ C₁) : eulerChar K ≤ 0 := by
  obtain ⟨P, hPfin, hP, hPc, hPχ⟩ := exists_closed_cap_pair K hK hconn hC₀ hC₁ hdis hbd
  let _ : Finite P.faces := hPfin.to_subtype
  have hle : eulerChar P ≤ 2 := hP.faceEulerChar_le_two P hPc
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_closed_cap_pair
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary.eulerChar_nonpos_of_boundary_eq_union
