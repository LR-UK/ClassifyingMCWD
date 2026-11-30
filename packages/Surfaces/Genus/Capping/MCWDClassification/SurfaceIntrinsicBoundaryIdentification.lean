module
public import MCWDClassification.AmbientHalfPlaneClosureCharts
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.BoundaryInvariant

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Retain both the closure side and the actual frontier in local ambient
complex coordinates, including points in the open interior. -/
theorem exists_closure_frontier_halfplane_coordinate
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S)
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) (p : closure S) :
    ∃ e : OpenPartialHomeomorph X ℂ, p.val ∈ e.source ∧
      (∀ x ∈ e.source, x ∈ closure S ↔ 0 ≤ (e x).re) ∧
      (∀ x ∈ e.source, x ∈ frontier S ↔ (e x).re = 0) := by
  by_cases hpS : p.val ∈ S
  · let c := chartAt ℂ p.val
    let T := Homeomorph.addLeft (1 - c p)
    let e := c.trans T.toOpenPartialHomeomorph
    have hpe : p.val ∈ e.source := ⟨mem_chart_source ℂ _, mem_univ _⟩
    have hep : e p = 1 := sub_add_cancel _ _
    let V := S ∩ e.source ∩ e ⁻¹' {z : ℂ | 0 < z.re}
    have hV : IsOpen V := by
      simpa only [V, inter_assoc] using hS.inter
        (e.isOpen_inter_preimage (isOpen_lt
          (f := fun _ : ℂ => (0 : ℝ)) continuous_const Complex.continuous_re))
    have hpV : p.val ∈ V := by
      refine ⟨⟨hpS, hpe⟩, ?_⟩
      change 0 < (e p).re
      rw [hep]
      norm_num
    let q := e.restrOpen V hV
    refine ⟨q, ⟨hpe, hpV⟩, ?_, ?_⟩
    · intro x hx
      exact iff_of_true (subset_closure hx.2.1.1) hx.2.2.le
    · intro x hx
      have hxS : x ∈ S := hx.2.1.1
      have hxpos : 0 < (q x).re := hx.2.2
      exact iff_of_false
        (fun h => h.2 (hS.interior_eq.symm ▸ hxS)) (ne_of_gt hxpos)
  · have hpf : p.val ∈ frontier S :=
      ⟨p.property, by simpa only [hS.interior_eq] using hpS⟩
    obtain ⟨e, hpe, he⟩ := hboundary p hpf
    exact ⟨e, hpe,
      fun x hx => (closure_frontier_of_local_right_halfplane e S he x hx).1,
      fun x hx => (closure_frontier_of_local_right_halfplane e S he x hx).2⟩

/-- The intrinsic boundary of the actual compact-core closure agrees with
its geometric frontier. The statement holds for any half-space atlas on
that closure, by the reused C0 invariance-of-domain chart-independence theorem. -/
theorem closure_manifold_boundary_iff_frontier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S)
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    [ChartedSpace (EuclideanHalfSpace 2) (closure S)] (p : closure S) :
    (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint p ↔ p.val ∈ frontier S := by
  obtain ⟨e, hpe, hcl, hfr⟩ :=
    exists_closure_frontier_halfplane_coordinate S hS hboundary p
  let q := e.trans EremenkosConjecture.complexPlaneHomeomorph.toOpenPartialHomeomorph
  have hpq : p.val ∈ q.source := ⟨hpe, mem_univ _⟩
  have hside : ∀ x ∈ q.source, x ∈ closure S ↔ 0 ≤ q x 0 :=
    fun x hx => hcl x hx.1
  obtain ⟨h, hph, hval⟩ :=
    exists_halfspace_chart_of_ambient_partial_coordinate (closure S) q hside p hpq
  have hzero :
      (modelWithCornersEuclideanHalfSpace 2) (h p) ∈
        frontier (range (modelWithCornersEuclideanHalfSpace 2)) ↔ (h p).val 0 = 0 := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  rw [LeanEval.Topology.ClassificationOfSurfaces.InvarianceOfDomain.isBoundaryPoint_iff_any_chart
    (modelWithCornersEuclideanHalfSpace 2) hph, hzero, hval]
  exact (hfr p.val hpe).symm

/-- The actual intrinsic boundary subspace of a constructed bordered
closure is homeomorphic, by its ambient inclusion, to the actual
geometric frontier. No circle parametrization is assumed. -/
theorem nonempty_homeomorph_closure_boundary_frontier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S)
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    [ChartedSpace (EuclideanHalfSpace 2) (closure S)] :
    Nonempty (↥((modelWithCornersEuclideanHalfSpace 2).boundary (closure S)) ≃ₜ
      ↥(frontier S)) := by
  let e : ↥((modelWithCornersEuclideanHalfSpace 2).boundary (closure S)) ≃ₜ
      ↥(frontier S) := {
    toFun := fun x => ⟨x.val.val,
      (closure_manifold_boundary_iff_frontier S hS hboundary x.val).mp x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩,
      (closure_manifold_boundary_iff_frontier S hS hboundary ⟨x.val, x.property.1⟩).mpr
        x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨e⟩

#print axioms exists_closure_frontier_halfplane_coordinate
#print axioms closure_manifold_boundary_iff_frontier
#print axioms nonempty_homeomorph_closure_boundary_frontier
end MCWDClassification
