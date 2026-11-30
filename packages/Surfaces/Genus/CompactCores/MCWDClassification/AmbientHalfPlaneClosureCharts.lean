module
public import MCWDClassification.SurfaceClosedHalfSpaceCharts
public import MCWDClassification.LocalHalfPlaneFrontier
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Transfer the actual closure and frontier through a partial right
half-plane coordinate. No regularity of the ambient boundary is assumed. -/
theorem closure_frontier_of_local_right_halfplane
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    ∀ x ∈ e.source,
      (x ∈ closure S ↔ 0 ≤ (e x).re) ∧
      (x ∈ frontier S ↔ (e x).re = 0) := by
  have hImage : e.IsImage S {z : ℂ | 0 < z.re} := fun _ hx => (hS _ hx).symm
  have hcl := hImage.closure
  have hfr := hImage.frontier
  rw [Complex.closure_setOfPred_lt_re] at hcl
  rw [Complex.frontier_setOfPred_lt_re] at hfr
  intro x hx
  exact ⟨(hcl.apply_mem_iff hx).symm, (hfr.apply_mem_iff hx).symm⟩

/-- Actual local right-half-plane descriptions at frontier points of an
open surface domain construct a half-space atlas on its closure.
Interior points use the existing surface chart, translated into the
strictly positive half-plane and restricted to the open domain. -/
theorem exists_chartedSpace_closure_of_boundary_halfplane_coordinates
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S)
    (hboundary : ∀ p ∈ frontier S,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure S)) := by
  apply exists_chartedSpace_of_ambient_partial_halfspace_coordinates
  intro p
  have hp : (p : X) ∈ closure S := p.property
  have hcoords : ∃ e : OpenPartialHomeomorph X ℂ,
      (p : X) ∈ e.source ∧
      ∀ x ∈ e.source, x ∈ closure S ↔ 0 ≤ (e x).re := by
    by_cases hpS : (p : X) ∈ S
    · let c := chartAt ℂ (p : X)
      let T := Homeomorph.addLeft (1 - c p)
      let e := c.trans T.toOpenPartialHomeomorph
      have hpe : (p : X) ∈ e.source := ⟨mem_chart_source ℂ _, mem_univ _⟩
      have hep : e p = 1 := by
        change (1 - c p) + c p = 1
        exact sub_add_cancel _ _
      let V := S ∩ e.source ∩ e ⁻¹' {z : ℂ | 0 < z.re}
      have hV : IsOpen V := by
        simpa only [V, inter_assoc] using hS.inter
          (e.isOpen_inter_preimage (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) continuous_const Complex.continuous_re))
      have hpV : (p : X) ∈ V := by
        exact ⟨⟨hpS, hpe⟩, by change 0 < (e p).re; rw [hep]; norm_num⟩
      let q := e.restrOpen V hV
      refine ⟨q, ⟨hpe, hpV⟩, ?_⟩
      intro x hx
      exact iff_of_true (subset_closure hx.2.1.1) hx.2.2.le
    · have hpf : (p : X) ∈ frontier S := ⟨hp, by simpa only [hS.interior_eq] using hpS⟩
      obtain ⟨e, hpe, he⟩ := hboundary p hpf
      exact ⟨e, hpe, fun x hx => (closure_frontier_of_local_right_halfplane e S he x hx).1⟩
  obtain ⟨e, hpe, he⟩ := hcoords
  let q := e.trans EremenkosConjecture.complexPlaneHomeomorph.toOpenPartialHomeomorph
  refine ⟨q, ⟨hpe, mem_univ _⟩, ?_⟩
  intro x hx
  exact he x hx.1

#print axioms closure_frontier_of_local_right_halfplane
#print axioms exists_chartedSpace_closure_of_boundary_halfplane_coordinates
end MCWDClassification
