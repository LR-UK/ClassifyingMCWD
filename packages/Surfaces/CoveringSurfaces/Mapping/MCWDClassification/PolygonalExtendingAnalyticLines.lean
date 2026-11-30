module
public import MCWDClassification.PolygonalAnalyticArcCharts

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The whole actual affine line of a nondegenerate complex segment is
closed and regular analytic at EVERY point, including segment endpoints. -/
theorem complex_affine_line_closed_regular (a b : ℂ) (hab : a ≠ b) :
    IsClosed {z : ℂ | ((z-a)/(b-a)).im = 0} ∧
      ∀ p ∈ {z : ℂ | ((z-a)/(b-a)).im = 0},
        FunctionTheory.HasRegularAnalyticArcAt {z : ℂ | ((z-a)/(b-a)).im = 0} p := by
  let q : ℂ → ℂ := fun z => (z-a)/(b-a)
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨isClosed_eq (Complex.continuous_im.comp ((continuous_id.sub continuous_const).div_const _))
    continuous_const, ?_⟩
  intro p hp
  have hq : AnalyticAt ℂ q p := (analyticAt_id.sub analyticAt_const).div_const
  have hdq : deriv q p ≠ 0 := by
    have hh : HasDerivAt q (1/(b-a)) p := by
      simpa only [q, id_eq] using ((hasDerivAt_id p).sub_const a).div_const (b-a)
    rw [hh.deriv]
    exact div_ne_zero one_ne_zero hd
  exact hasRegularAnalyticArcAt_preimage_noncritical hq hdq
    (hasRegularAnalyticArcAt_real_axis hp)

/-- A closed segment, including BOTH corner endpoints, lies on its
actual extending affine line. -/
theorem complex_segment_subset_affine_line {a b : ℂ} (hab : a ≠ b) :
    segment ℝ a b ⊆ {z : ℂ | ((z-a)/(b-a)).im = 0} := by
  rw [segment_eq_image_lineMap]
  rintro z ⟨t, _, rfl⟩
  have heq : AffineMap.lineMap a b t = a + (t : ℂ)*(b-a) := by
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  change ((AffineMap.lineMap a b t-a)/(b-a)).im = 0
  rw [heq, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.symm)]
  simp

/-- Exact transport of an actual plane segment in the fixed complex-plane
coordinates; the existing linear-isometry identification is reused. -/
theorem complexPlaneHomeomorph_preimage_segment (a b : Schoenflies.Plane) :
    EremenkosConjecture.complexPlaneHomeomorph ⁻¹' segment ℝ a b =
      segment ℝ (EremenkosConjecture.complexPlaneHomeomorph.symm a)
        (EremenkosConjecture.complexPlaneHomeomorph.symm b) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  let A := Complex.orthonormalBasisOneI.repr.toLinearMap.toAffineMap
  have hA : (A : ℂ → Schoenflies.Plane) = e := by
    change (Complex.orthonormalBasisOneI.repr : ℂ → Schoenflies.Plane) =
      (EremenkosConjecture.complexPlaneHomeomorph : ℂ → Schoenflies.Plane)
    rw [complexPlaneHomeomorph_eq_orthonormalBasis]
    rfl
  have hh : e '' segment ℝ (e.symm a) (e.symm b) = segment ℝ a b := by
    simpa only [hA, e.apply_symm_apply] using image_segment ℝ A (e.symm a) (e.symm b)
  rw [← hh, preimage_image_eq _ e.injective]

/-- The retained finite polygon witnesses construct finitely many genuine
whole analytic lines covering the ENTIRE target frontier, including all
corners. No analytic extension or finite-line cover is a premise. -/
theorem finite_polygonal_family_extending_analytic_lines
    (s : Finset (Set ℂ))
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ L : Finset (Set ℂ), (⋃ C ∈ s, C) ⊆ ⋃ A ∈ L, A ∧
      ∀ A ∈ L, IsClosed A ∧ ∀ p ∈ A, FunctionTheory.HasRegularAnalyticArcAt A p := by
  classical
  let e := EremenkosConjecture.complexPlaneHomeomorph
  choose J hJ using (fun C : s => hcircle C.val C.property)
  let ι := Σ C : s, Fin (J C).n
  let A := fun i : ι => e.symm ((J i.1).vertex (i.2.val : ZMod (J i.1).n))
  let B := fun i : ι => e.symm ((J i.1).vertex ((i.2.val : ZMod (J i.1).n)+1))
  let line := fun i : ι => {z : ℂ | ((z-A i)/(B i-A i)).im = 0}
  have hne (i : ι) : A i ≠ B i := e.symm.injective.ne ((J i.1).adjacent_ne _)
  let L := Finset.univ.image line
  refine ⟨L, ?_, ?_⟩
  · intro z hz
    obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp hz
    let c : s := ⟨C, hCs⟩
    have hzc : e z ∈ (J c).carrier := by
      rw [hJ c]
      exact mem_image_of_mem e hzC
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzc
    let : NeZero (J c).n := ⟨by have := (J c).three_le; omega⟩
    let i : ι := ⟨c, ⟨j.val, ZMod.val_lt j⟩⟩
    have hzseg : z ∈ segment ℝ (A i) (B i) := by
      have hp : z ∈ e ⁻¹' segment ℝ ((J c).vertex j) ((J c).vertex (j+1)) := hzj
      rw [complexPlaneHomeomorph_preimage_segment] at hp
      simpa only [A, B, i, ZMod.natCast_zmod_val] using hp
    exact mem_iUnion₂.mpr ⟨line i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      complex_segment_subset_affine_line (hne i) hzseg⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact complex_affine_line_closed_regular (A i) (B i) (hne i)

end MCWDClassification

