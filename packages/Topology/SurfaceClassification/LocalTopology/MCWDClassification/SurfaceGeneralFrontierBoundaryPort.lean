module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original generic frontier/boundary-complex proofs.
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; only generic invariance alias calls and imports adapted. -/
public import MCWDClassification.SurfaceGeneralChartInvariancePort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInvariance
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.BoundaryOfBall
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.VertexChart
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.BallCoordinates
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def stdClosedTarget (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | (∀ i, 0 ≤ WithLp.ofLp y i) ∧ ∑ i, WithLp.ofLp y i ≤ 1}

private theorem interior_stdClosedTarget (n : ℕ) :
    interior (stdClosedTarget n) = stdTarget n := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ (Fin (n + 1) → ℝ) :=
    PiLp.homeomorph 2 fun _ : Fin (n + 1) => ℝ
  have htarget : stdClosedTarget n = e ⁻¹' DifferentialGeometry.Simplex.coordinateSimplex (n + 1) :=
      by
    rfl
  rw [htarget, ← e.preimage_interior,
    DifferentialGeometry.Simplex.interior_coordinateSimplex]
  rfl

private theorem stdProj_mem_stdClosedTarget (n : ℕ) {x : Fin (n + 2) → ℝ}
    (hx : x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) : stdProj n x ∈ stdClosedTarget n := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [ofLp_stdProj]
    exact hx.1 _
  · simp_rw [ofLp_stdProj]
    have hsum := hx.2
    rw [Fin.sum_univ_castSucc] at hsum
    linarith [hx.1 (Fin.last (n + 1))]

theorem mem_interior_image_of_isPLHomeomorphOn_stdSimplex
    {n : ℕ} {f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P)
    {x : Fin (n + 2) → ℝ} (hx : x ∈ openSimplex (stdVertices n)) :
    f x ∈ interior P := by
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => f (stdLift n y)
  have hgcont : ContinuousOn g (stdTarget n) :=
    hf.isPiecewiseAffineOn.continuousOn.comp (continuous_stdLift n).continuousOn
      fun y hy => openSimplex_stdVertices_subset_stdSimplex (stdLift_mem_openSimplex n hy)
  have hginj : InjOn g (stdTarget n) := by
    intro y hy z hz hyz
    have hlift := hf.bijOn.injOn
      (openSimplex_stdVertices_subset_stdSimplex (stdLift_mem_openSimplex n hy))
      (openSimplex_stdVertices_subset_stdSimplex (stdLift_mem_openSimplex n hz)) hyz
    simpa only [stdProj_stdLift] using congrArg (stdProj n) hlift
  have hgopen : IsOpen (g '' stdTarget n) :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_allDimensions
      (isOpen_stdTarget n) hgcont hginj
  have hsub : g '' stdTarget n ⊆ P := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf.bijOn.mapsTo
      (openSimplex_stdVertices_subset_stdSimplex (stdLift_mem_openSimplex n hy))
  apply interior_maximal hsub hgopen
  refine ⟨stdProj n x, stdProj_mem_stdTarget n hx, ?_⟩
  change f (stdLift n (stdProj n x)) = f x
  rw [stdLift_stdProj_of_mem n hx]

private theorem not_mem_interior_of_mem_boundaryComplex_of_isPLBall
    {n : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin (n + 1)))]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    [Finite K.faces] (hK : IsPLBall (n + 1) K.space) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (boundaryComplex (n + 1) K).space) : x ∉ interior K.space := by
  obtain ⟨f, hf⟩ := hK
  rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hf] at hx
  obtain ⟨y, hyB, rfl⟩ := hx
  intro hyint
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z => stdProj n (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) z)
  have hgcont : ContinuousOn g (interior K.space) :=
    (continuous_stdProj n).comp_continuousOn
      (hf.isPiecewiseAffineOn_invFunOn.continuousOn.mono interior_subset)
  have hginj : InjOn g (interior K.space) := by
    intro z hz w hw hzw
    have hzK : z ∈ K.space := interior_subset hz
    have hwK : w ∈ K.space := interior_subset hw
    have hzinv := hf.bijOn.surjOn.mapsTo_invFunOn hzK
    have hwinv := hf.bijOn.surjOn.mapsTo_invFunOn hwK
    have hliftz := stdLift_stdProj n hzinv.2
    have hliftw := stdLift_stdProj n hwinv.2
    have hinveq : Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) z =
        Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) w := by
      calc
        Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) z =
            stdLift n (stdProj n (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) z)) :=
          hliftz.symm
        _ = stdLift n (stdProj n
            (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) w)) := by
          exact congrArg (stdLift n) hzw
        _ = Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) w := hliftw
    calc
      z = f (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) z) :=
        (hf.bijOn.invOn_invFunOn.2 hzK).symm
      _ = f (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) w) := congrArg f hinveq
      _ = w := hf.bijOn.invOn_invFunOn.2 hwK
  have hgopen : IsOpen (g '' interior K.space) :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_allDimensions isOpen_interior hgcont hginj
  have hsub : g '' interior K.space ⊆ stdClosedTarget n := by
    rintro _ ⟨z, hz, rfl⟩
    exact stdProj_mem_stdClosedTarget n (hf.bijOn.surjOn.mapsTo_invFunOn (interior_subset hz))
  have hgy : g (f y) ∈ interior (stdClosedTarget n) :=
    interior_maximal hsub hgopen ⟨f y, hyint, rfl⟩
  rw [interior_stdClosedTarget] at hgy
  have hyS : y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := simplexBoundary_stdVertices_space_subset n hyB
  have hinv := hf.bijOn.invOn_invFunOn.1 hyS
  change stdProj n (Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (f y)) ∈ stdTarget n at hgy
  rw [hinv] at hgy
  have hopen : y ∈ openSimplex (stdVertices n) := by
    rw [← stdLift_stdProj n (x := y) hyS.2]
    exact stdLift_mem_openSimplex n hgy
  rw [simplexBoundary_space _ _ (two_le_card_stdVertices n)] at hyB
  exact notMem_boundary_of_mem_openSimplex (stdVertices_affineIndependent n) hopen hyB

private theorem IsSubdivision.isPLHomeomorphOn_id [FiniteDimensional ℝ E]
    {K K' : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (h : IsSubdivision K' K) : IsPLHomeomorphOn id K.space K'.space := by
  have hpa : IsPiecewiseAffineOn (id : E → E) K.space :=
    isPiecewiseAffineOn_space_of_forall_face K fun _ _ =>
      ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩
  have hinv : IsPiecewiseAffineOn (Function.invFunOn id K.space) K.space :=
    hpa.congr fun y hy => (bijOn_id K.space).invOn_invFunOn.1 hy
  rw [h.space_eq]
  exact ⟨bijOn_id K.space, hpa, hinv⟩

open Classical in
private theorem mem_boundaryComplex_space_iff_isPLBall_geometricLink_of_singleton
    [FiniteDimensional ℝ E] {n : ℕ} (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {x : E} (hx : {x} ∈ K.faces) :
    x ∈ (boundaryComplex (n + 1) K).space ↔
      IsPLBall n (SimplicialComplex.geometricLink K {x}).space := by
  exact (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision K K hK
    (IsSubdivision.refl K) hx).symm

open Classical in
private theorem not_mem_interior_space_of_isPLBall_geometricLink
    {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    [Finite K.faces] {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : {x} ∈ K.faces)
    (hball : IsPLBall n
      (@SimplicialComplex.geometricLink _ _ _ _ _ _ (Classical.decEq _) K {x}).space) :
    x ∉ interior K.space := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  intro hxint
  have hstarNhds : closedStar K x ∈ 𝓝 x :=
    closedStar_mem_nhds K (mem_interior_iff_mem_nhds.mp hxint)
  let L := starComplex K x
  have hLfin : L.faces.Finite := starComplex_faces_finite K x
  let _ : Finite L.faces := hLfin.to_subtype
  have hxL : {x} ∈ L.faces := singleton_mem_starComplex K x hx
  have hlinkL : IsPLBall n (SimplicialComplex.geometricLink L {x}).space := by
    rw [geometricLink_starComplex]
    exact hball
  have hLB : x ∈ (boundaryComplex (n + 1) L).space :=
    (boundaryComplex (n + 1) L).convexHull_subset_space
      (mem_boundaryComplex_faces_of_isPLBall (n + 1) L hxL (by simp) (by simpa using hlinkL))
      (subset_convexHull ℝ _ (by simp))
  have hLball : IsPLBall (n + 1) L.space := by
    rw [starComplex_space K x hx, closedStar_eq_coneComplex_space K hx]
    exact (isConeBase_geometricLink K).isPLBall_of_isPLBall hball
  have hnot := not_mem_interior_of_mem_boundaryComplex_of_isPLBall L hLball hLB
  apply hnot
  rw [starComplex_space K x hx]
  exact mem_interior_iff_mem_nhds.mpr hstarNhds

open Classical in
private theorem frontier_space_subset_boundaryComplex_space {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    frontier K.space ⊆
      (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space := by
  classical
  have hclosed : IsClosed K.space := (isPolyhedron_space K).isCompact.isClosed
  intro x hx
  rw [hclosed.frontier_eq] at hx
  obtain ⟨K', hK', hfin', hx'⟩ := exists_isSubdivision_singleton_mem K hx.1
  let _ : Finite K'.faces := hfin'.to_subtype
  have hman := hK.of_isSubdivision hK'
  have hid := hK'.isPLHomeomorphOn_id
  rcases hman x hx' with hsph | hball
  · exfalso
    apply hx.2
    have hxi : x ∈ interior (closedStar K' x) := by
      obtain ⟨g, hg, -, hgc⟩ := exists_starHomeo K' hx' hsph
      have h := mem_interior_image_of_isPLHomeomorphOn_stdSimplex hg
        (stdCenter_mem_openSimplex n)
      simpa only [hgc] using h
    have hxi' := interior_mono (closedStar_subset_space K' x) hxi
    rwa [hK'.space_eq] at hxi'
  · have hxB' :=
      (mem_boundaryComplex_space_iff_isPLBall_geometricLink_of_singleton K' hman hx').mpr hball
    exact (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn K K' hK hid hx.1).mp hxB'

open Classical in
private theorem exists_isSubdivision_singleton_mem_boundaryComplex_space {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hxB : x ∈ (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space) :
    ∃ K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      IsSubdivision K' K ∧ K'.faces.Finite ∧ {x} ∈ K'.faces ∧
        x ∈ (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K').space := by
  classical
  obtain ⟨s, hs, hxs⟩ :=
    (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).mem_space_iff.mp hxB
  have hxK : x ∈ K.space := K.convexHull_subset_space hs.1 hxs
  obtain ⟨K', hK', hfin', hx'⟩ := exists_isSubdivision_singleton_mem K hxK
  refine ⟨K', hK', hfin', hx', ?_⟩
  let _ : Finite K'.faces := hfin'.to_subtype
  have hid := hK'.isPLHomeomorphOn_id
  exact (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn K K' hK hid hxK).mpr hxB

open Classical in
private theorem not_mem_interior_space_of_mem_boundaryComplex_space {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hxB : x ∈ (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space) :
    x ∉ interior K.space := by
  classical
  obtain ⟨K', hK', hfin', hx', hxB'⟩ :=
    exists_isSubdivision_singleton_mem_boundaryComplex_space hK hxB
  let _ : Finite K'.faces := hfin'.to_subtype
  have hman := hK.of_isSubdivision hK'
  have hball :=
    (mem_boundaryComplex_space_iff_isPLBall_geometricLink_of_singleton K' hman hx').mp hxB'
  intro hxint
  have hxint' : x ∈ interior K'.space := by
    rwa [hK'.space_eq]
  exact not_mem_interior_space_of_isPLBall_geometricLink K' hx' hball hxint'

open Classical in
private theorem boundaryComplex_space_subset_frontier_space {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space ⊆
      frontier K.space := by
  classical
  have hclosed : IsClosed K.space := (isPolyhedron_space K).isCompact.isClosed
  intro x hxB
  obtain ⟨s, hs, hxs⟩ :=
    (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).mem_space_iff.mp hxB
  rw [hclosed.frontier_eq]
  exact ⟨K.convexHull_subset_space hs.1 hxs,
    not_mem_interior_space_of_mem_boundaryComplex_space hK hxB⟩

open Classical in
theorem frontier_space_eq_boundaryComplex_space {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    frontier K.space =
      (@boundaryComplex _ _ _ (Classical.decEq _) (n + 1) K).space :=
  Subset.antisymm (frontier_space_subset_boundaryComplex_space hK)
    (boundaryComplex_space_subset_frontier_space hK)


end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.stdClosedTarget
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.interior_stdClosedTarget
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.stdProj_mem_stdClosedTarget
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_interior_image_of_isPLHomeomorphOn_stdSimplex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.not_mem_interior_of_mem_boundaryComplex_of_isPLBall
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsSubdivision.isPLHomeomorphOn_id
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_boundaryComplex_space_iff_isPLBall_geometricLink_of_singleton
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.not_mem_interior_space_of_isPLBall_geometricLink
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.frontier_space_subset_boundaryComplex_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isSubdivision_singleton_mem_boundaryComplex_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.not_mem_interior_space_of_mem_boundaryComplex_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.boundaryComplex_space_subset_frontier_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.frontier_space_eq_boundaryComplex_space
