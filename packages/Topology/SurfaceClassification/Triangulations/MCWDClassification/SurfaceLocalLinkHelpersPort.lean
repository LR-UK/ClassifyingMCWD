module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors

Selected original helper proofs from qinz1yang/differential-geometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f. Exact original files and ranges
are recorded in closed-surface-port/selected-source-provenance.json.
Module exposure, import paths and Lean-version compatibility are adapted.
The two invariance-of-domain wrappers are specialised to dimension two;
all other selected statements and proofs retain their original scope.
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CircleManifoldClassification
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.Brouwer

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Topology

namespace DifferentialGeometry.Topology
-- These two invariance-of-domain wrappers are used only for the plane.
-- Specialise to that model so the existing verified planar Brouwer instance
-- suffices; no new general-dimensional fixed-point theorem is imported.
theorem invariance_of_domain_isOpen_image
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f U) (hinj : Set.InjOn f U) : IsOpen (f '' U) :=
  LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.invariance_of_domain_open_map
    f U hU hf hinj

theorem isOpen_range_of_isOpen_of_continuous_injective_real
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (f : U → M)
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpen (range f) :=
  LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.isOpen_range_of_isOpen_of_continuous_injective
    I hU f hf hinj

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Algebra

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

theorem linearCombination_image_stdSimplex (v : ι → E) :
    Fintype.linearCombination ℝ v '' Convexity.StdSimplex.coordinateSet ℝ ι = convexHull ℝ (range v) := by
  classical
  have hmap : (Fintype.linearCombination ℝ v) ∘ (fun i : ι => Pi.single i (1 : ℝ)) = v := by
    funext i
    simp only [Function.comp_apply, Fintype.linearCombination_apply_single, one_smul]
  rw [← Convexity.StdSimplex.convexHull_range_single_eq_coordinateSet, LinearMap.image_convexHull, ← range_comp, hmap]

end Algebra

theorem isPLHomeomorphOn_linearCombination_of_affineIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v) :
    IsPLHomeomorphOn (Fintype.linearCombination ℝ v) (Convexity.StdSimplex.coordinateSet ℝ ι) (convexHull ℝ (range v)) := by
  have himage := linearCombination_image_stdSimplex v
  have hinj : InjOn (Fintype.linearCombination ℝ v) (Convexity.StdSimplex.coordinateSet ℝ ι) := by
    intro x hx y hy hxy
    apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv x y hx.2 hy.2
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx.2,
      Finset.affineCombination_eq_linear_combination _ _ _ hy.2]
    exact hxy
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isHPolytope_stdSimplex ι).isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (Fintype.linearCombination ℝ v).toAffineMap
      (isHPolytope_stdSimplex ι))
    ⟨fun _ hx => himage.subset ⟨_, hx, rfl⟩, hinj, fun _ hy => himage.symm.subset hy⟩

theorem exists_mem_ball_apply_one_neg_of_injOn
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ContinuousOn G (Metric.ball c r)) (hGi : InjOn G (Metric.ball c r))
    (hzero : G c 1 = 0) : ∃ z ∈ Metric.ball c r, G z 1 < 0 := by
  have hopen := invariance_of_domain_isOpen_image Metric.isOpen_ball hG hGi
  have hmem : G c ∈ G '' Metric.ball c r := ⟨c, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen _ hmem
  let q := G c - (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hq : q ∈ Metric.ball (G c) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : q - G c = -((ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      simp [q]
    rw [this, norm_neg, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨z, hz, hzq⟩ := hεsub hq
  refine ⟨z, hz, ?_⟩
  rw [hzq]
  simp [q, hzero]
  linarith

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
open Classical in
theorem affineIndependent_triple_of_mem_faces (K : Geometry.SimplicialComplex ℝ E)
    {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ({a, b, c} : Finset E) ∈ K.faces) : AffineIndependent ℝ ![a, b, c] := by
  have hK := K.indep h
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hinj : Function.Injective ![a, b, c] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let f : Fin 3 ↪ ({a, b, c} : Finset E) :=
    ⟨fun i => ⟨![a, b, c] i, by fin_cases i <;> simp⟩, fun i j hij =>
      hinj (congrArg Subtype.val hij)⟩
  have heq : ((↑) : ({a, b, c} : Finset E) → E) ∘ f = ![a, b, c] := by
    funext i
    rfl
  rw [← heq]
  exact hK.comp_embedding f

omit [FiniteDimensional ℝ E] in
theorem linearCombination_triple_apply (a b c : E) (x : Fin 3 → ℝ) :
    Fintype.linearCombination ℝ ![a, b, c] x = x 0 • a + x 1 • b + x 2 • c := by
  simp [Fintype.linearCombination_apply, Fin.sum_univ_three]

theorem mem_stdSimplex_triple {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 1) : ![x, y, z] ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using hsum

end Complex

theorem isPreconnected_ball_sdiff_center (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
    norm_num
  have heq : Metric.ball c r \ {c} =
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => c + q.2 • q.1) ''
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo 0 r) := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      have hne : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr hne
      refine ⟨(‖z - c‖⁻¹ • (z - c), ‖z - c‖), ⟨?_, hpos, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      · rw [← dist_eq_norm]
        exact hz
      · simp only
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    · rintro ⟨⟨u, t⟩, ⟨hu, ht0, htr⟩, rfl⟩
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
          Real.norm_of_nonneg ht0.le]
        exact htr
      · intro h
        have h' : t • u = 0 := by
          have := congrArg (· - c) h
          simpa using this
        rcases smul_eq_zero.mp h' with h0 | h0
        · exact ht0.ne' h0
        · rw [h0, norm_zero] at hu1
          exact zero_ne_one hu1
  rw [heq]
  exact ((isConnected_sphere hrank 0 zero_le_one).isPreconnected.prod isPreconnected_Ioo).image
    _ (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => c + q.2 • q.1).continuousOn

section Complex2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem biUnion_convexHull_superset_mem_nhdsWithin
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {t : Finset E} (ht : t ∈ K.faces)
    {y : E} (hy : y ∈ openSimplex t) :
    (⋃ σ ∈ {σ ∈ K.faces | t ⊆ σ}, convexHull ℝ (σ : Set E)) ∈ 𝓝[K.space] y := by
  set B := ⋃ σ ∈ {σ ∈ K.faces | ¬ t ⊆ σ}, convexHull ℝ (σ : Set E)
  have hB : IsClosed B := ((Set.toFinite K.faces).subset fun _ h => h.1).isClosed_biUnion
    fun σ _ => (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyB : y ∉ B := by
    intro hyB
    obtain ⟨σ, ⟨hσ, hnt⟩, hyσ⟩ := mem_iUnion₂.mp hyB
    exact hnt (face_subset_of_mem_openSimplex_of_mem_convexHull K ht hσ hy hyσ)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Bᶜ, hB.isOpen_compl.mem_nhds hyB, ?_⟩
  rintro x ⟨hxB, hxK⟩
  obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.mp hxK
  by_cases hts : t ⊆ σ
  · exact mem_iUnion₂.mpr ⟨σ, ⟨hσ, hts⟩, hxσ⟩
  · exact (hxB (mem_iUnion₂.mpr ⟨σ, ⟨hσ, hts⟩, hxσ⟩)).elim

end Complex2

section Complex3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
open Classical in
theorem range_vecCons_triple (a b c : E) : range ![a, b, c] = ↑({a, b, c} : Finset E) := by
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

end Complex3

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.invariance_of_domain_isOpen_image
#print axioms DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective_real
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.linearCombination_image_stdSimplex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLHomeomorphOn_linearCombination_of_affineIndependent
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_mem_ball_apply_one_neg_of_injOn
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.affineIndependent_triple_of_mem_faces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.linearCombination_triple_apply
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_stdSimplex_triple
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPreconnected_ball_sdiff_center
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.biUnion_convexHull_superset_mem_nhdsWithin
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.range_vecCons_triple
