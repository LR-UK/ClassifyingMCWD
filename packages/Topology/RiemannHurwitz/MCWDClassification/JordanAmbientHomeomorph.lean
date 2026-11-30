module
public import EremenkosConjecture.JordanBoundaryEquivalence
public import EremenkosConjecture.JordanSimplyConnected
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Circle homogeneity gives a homeomorphism between Jordan curves carrying
one prescribed point to another. The public curve predicates are retained. -/
theorem exists_pointed_jordan_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {D : Set Y} (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) {p : X} (hp : p ∈ C) {q : Y} (hq : q ∈ D) :
    ∃ e : ↥C ≃ₜ ↥D, e ⟨p, hp⟩ = ⟨q, hq⟩ := by
  obtain ⟨eC⟩ := TauCeti.isJordanCurve_iff.mp hC
  obtain ⟨eD⟩ := TauCeti.isJordanCurve_iff.mp hD
  let a : Circle := eC ⟨p, hp⟩
  let b : Circle := eD ⟨q, hq⟩
  refine ⟨eC.trans ((Homeomorph.mulLeft (b * a⁻¹)).trans eD.symm), ?_⟩
  change eD.symm ((b * a⁻¹) * a) = ⟨q, hq⟩
  simp [mul_assoc, b]

/-- Reuse the existing full relative Schoenflies theorem, with the Tau Ceti
curve interface and a prescribed image point. -/
theorem exists_pointed_jordan_ambient_homeomorph
    {C D : Set Schoenflies.Plane} (hC : TauCeti.IsJordanCurve C)
    (hD : TauCeti.IsJordanCurve D) {p : Schoenflies.Plane} (hp : p ∈ C)
    {q : Schoenflies.Plane} (hq : q ∈ D) :
    ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, F '' C = D ∧ F p = q := by
  obtain ⟨e, he⟩ := exists_pointed_jordan_homeomorph hC hD hp hq
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (EremenkosConjecture.schoenflies_isJordanCurve_of_tauCeti hC)
    (EremenkosConjecture.schoenflies_isJordanCurve_of_tauCeti hD) e
  refine ⟨F, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hF ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).property
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [hF]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  · exact (hF ⟨p, hp⟩).trans (congrArg Subtype.val he)

/-- A complex Jordan curve can be taken to the model square boundary,
with the chosen point at the midpoint of its right-hand edge. This is the
ambient coordinate used to build actual domain boundary charts. -/
theorem exists_jordan_square_coordinate {C : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    {p : ℂ} (hp : p ∈ C) :
    ∃ H : ℂ ≃ₜ Schoenflies.Plane,
      H '' C = Schoenflies.modelCurve ∧ H p = Schoenflies.Plane.mk 1 0 := by
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have hmodel : TauCeti.IsJordanCurve Schoenflies.modelCurve :=
    EremenkosConjecture.tauCeti_isJordanCurve_of_schoenflies
      Schoenflies.isJordanCurve_modelCurve
  have hq : Schoenflies.Plane.mk 1 0 ∈ Schoenflies.modelCurve := by
    simp [Schoenflies.modelCurve, Schoenflies.Plane.supNorm]
  obtain ⟨F, hFC, hFp⟩ := exists_pointed_jordan_ambient_homeomorph
    (hC.image_homeomorph E) hmodel (mem_image_of_mem E hp) hq
  refine ⟨E.trans F, ?_, hFp⟩
  change (F ∘ E) '' C = Schoenflies.modelCurve
  rw [image_comp]
  exact hFC

end MCWDClassification
