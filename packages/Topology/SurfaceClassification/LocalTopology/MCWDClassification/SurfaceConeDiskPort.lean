module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original TorusOfOrientableEulerCharZero declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; selected proof bodies unchanged. -/
public import MCWDClassification.SurfaceConeBaseFlatPort
public import MCWDClassification.SurfaceProductCoordinatesPort
public import MCWDClassification.SurfaceSimplexBoundaryImagePort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_cone_disk_of_isPLSphere_one {C : Set E} (hC : IsPLSphere 1 C) :
    ∃ (D : Set (E × ℝ)) (r : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      r '' stdSimplexBoundary 2 = C ×ˢ {0} ∧
      ∀ y ∈ D, 0 ≤ y.2 ∧ (y.2 = 0 → y ∈ C ×ˢ ({0} : Set ℝ)) := by
  classical
  have hB : IsPolyhedron (C ×ˢ ({0} : Set ℝ)) := isPolyhedron_prod_singleton hC.isPolyhedron 0
  obtain ⟨Lc, hLcfin, hLcspace⟩ := hB.exists_simplicialComplex
  let _ : Finite Lc.faces := hLcfin.to_subtype
  have hLc0 : ∀ q ∈ Lc.space, (q : E × ℝ).2 = 0 := by
    rw [hLcspace]
    rintro q ⟨-, hq⟩
    exact hq
  have hbase := isConeBase_of_snd_eq_zero Lc hLc0 (0 : E)
  have hsph : IsPLSphere 1 Lc.space :=
    hLcspace ▸ hC.of_isPLHomeomorphOn (hC.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  obtain ⟨f, hf⟩ := hsph
  have hf' : IsPLHomeomorphOn f
      (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).space Lc.space := by
    rw [simplexBoundary_stdVertices_space]
    exact hf
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  obtain ⟨g, hg, hgf, -, -⟩ := exists_isPLHomeomorphOn_coneComplex (isConeBase_std 1) hbase hf'
  rw [coneComplex_std_space] at hg
  refine ⟨(coneComplex hbase).space, g, hg, ?_, ?_⟩
  · rw [← simplexBoundary_stdVertices_space, hgf.image_eq, hf'.image_eq, hLcspace]
  · intro y hy
    rcases (mem_coneComplex_space_iff hbase).mp hy with rfl | ⟨z, hz, s, hs, hs1, rfl⟩
    · refine ⟨zero_le_one, fun h => ?_⟩
      norm_num at h
    · have hz0 := hLc0 z hz
      have hy2 : ((((0 : E), (1 : ℝ)) : E × ℝ) + s • (z - ((0 : E), (1 : ℝ)))).2 = 1 - s := by
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hz0]
        ring
      rw [hy2]
      refine ⟨by linarith, fun h => ?_⟩
      have hs' : s = 1 := by linarith
      rw [hs', one_smul, add_sub_cancel]
      exact hLcspace ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_cone_disk_of_isPLSphere_one
