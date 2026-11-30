module
public import MCWDClassification.PolygonalArcLocalEdgeGeometry
public import MCWDClassification.PolygonalArcComplexCornerGerms

@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification

/-- Original complex coordinates transport the ACTUAL closed segment
exactly. This is an affine-isometry identity, not a selected replacement. -/
theorem complexPlaneHomeomorph_preimage_segment (a b : Plane) :
    EremenkosConjecture.complexPlaneHomeomorph ⁻¹' segment ℝ a b =
      segment ℝ (EremenkosConjecture.complexPlaneHomeomorph.symm a)
        (EremenkosConjecture.complexPlaneHomeomorph.symm b) := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  let L := Complex.orthonormalBasisOneI.repr.toLinearMap.toAffineMap
  have hL : (L : ℂ → Plane) = E := by
    change (Complex.orthonormalBasisOneI.repr : ℂ → Plane) =
      (EremenkosConjecture.complexPlaneHomeomorph : ℂ → Plane)
    rw [complexPlaneHomeomorph_eq_orthonormalBasis]
    rfl
  have him : E '' segment ℝ (E.symm a) (E.symm b) = segment ℝ a b := by
    simpa only [hL,E.apply_symm_apply] using image_segment ℝ L (E.symm a) (E.symm b)
  rw [←him,preimage_image_eq _ E.injective]

/-- Away from DERIVED finite original vertices, the SAME polygonal arc
has actual analytic charts. Interior vertices themselves are handled by
topological real charts, not by an analyticity assumption. -/
theorem preArc_complex_nonvertex_regular_analytic {n : ℕ} (B : PreArc n) {z : ℂ}
    (hz : EremenkosConjecture.complexPlaneHomeomorph z ∈ B.carrier)
    (hzv : z ∉ EremenkosConjecture.complexPlaneHomeomorph.symm '' (B.vertex '' Iic (n+1))) :
    FunctionTheory.HasRegularAnalyticArcAt
      (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier) z := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have hpv : E z ∉ B.vertex '' Iic (n+1) := by
    rintro ⟨j,hj,hje⟩
    exact hzv ⟨B.vertex j,⟨j,hj,rfl⟩,by rw [hje];exact E.symm_apply_apply z⟩
  obtain ⟨i,_,hi,hlocal⟩ := preArc_nonvertex_locally_one_edge B hz hpv
  have harc := hasRegularAnalyticArcAt_plane_segment_preimage (B.vertex_ne (i := i)) hi
  apply hasRegularAnalyticArcAt_congr_nhds harc
  filter_upwards [E.continuous.continuousAt.eventually hlocal] with w hw
  exact hw.symm

/-- The original TRUE endpoints of the realized target arc have actual
one-segment germs in the fixed complex coordinates. -/
theorem preArc_complex_endpoint_segment_germs {n : ℕ} (B : PreArc n) :
    (∀ᶠ z in 𝓝 (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0)),
      EremenkosConjecture.complexPlaneHomeomorph z ∈ B.carrier ↔
      z ∈ segment ℝ (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 0))
        (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex 1))) ∧
    (∀ᶠ z in 𝓝 (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (n+1))),
      EremenkosConjecture.complexPlaneHomeomorph z ∈ B.carrier ↔
      z ∈ segment ℝ (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex (n+1)))
        (EremenkosConjecture.complexPlaneHomeomorph.symm (B.vertex n))) := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have hc (p : Plane) : Tendsto E (𝓝 (E.symm p)) (𝓝 p) := by
    have hh : ContinuousAt E (E.symm p) := E.continuous.continuousAt
    change Tendsto E (𝓝 (E.symm p)) (𝓝 (E (E.symm p))) at hh
    simpa only [E.apply_symm_apply] using hh
  obtain ⟨h0,h1⟩ := preArc_endpoint_segment_germs B
  constructor
  · have hg := (hc (B.vertex 0)).eventually h0
    simpa only [E,←mem_preimage,complexPlaneHomeomorph_preimage_segment] using hg
  · have hg := (hc (B.vertex (n+1))).eventually h1
    simpa only [E,←mem_preimage,complexPlaneHomeomorph_preimage_segment] using hg

/-- The actual finite ALL-vertex marker set contains true endpoints;
every remaining marker is exactly a genuine interior vertex of the SAME
ordered list. No endpoint/corner identification is assumed. -/
theorem preArc_complex_finite_vertex_markers {n : ℕ} (B : PreArc n) :
    let E := EremenkosConjecture.complexPlaneHomeomorph
    let P := {E.symm (B.vertex 0),E.symm (B.vertex (n+1))}
    let Q := E.symm '' (B.vertex '' Iic (n+1))
    Q.Finite ∧ P ⊆ Q ∧ ∀ y ∈ Q,y ∉ P →
      ∃ i,i < n ∧ y = E.symm (B.vertex (i+1)) := by
  dsimp only
  let E := EremenkosConjecture.complexPlaneHomeomorph
  refine ⟨(finite_Iic (n+1)).image B.vertex |>.image E.symm,?_,?_⟩
  · intro y hy
    rcases hy with rfl | hy
    · exact ⟨B.vertex 0,⟨0,by simp,rfl⟩,rfl⟩
    · rcases hy with rfl
      exact ⟨B.vertex (n+1),⟨n+1,show n+1 ≤ n+1 from le_rfl,rfl⟩,rfl⟩
  · rintro y ⟨v,⟨j,hj,rfl⟩,rfl⟩ hy
    have hj0 : j ≠ 0 := by intro h;subst j;exact hy (Or.inl rfl)
    have hjN : j ≠ n+1 := by intro h;subst j;exact hy (Or.inr rfl)
    have hji : j = (j-1)+1 := by omega
    exact ⟨j-1,by change j ≤ n+1 at hj;omega,by rw [←hji]⟩

end MCWDClassification

