module
public import MCWDClassification.SurfaceExactOpenRegionCharts
public import MCWDClassification.AmbientHalfPlaneClosureCharts
public import Mathlib.Analysis.Complex.Circle

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The actual arc of a parametrized boundary circle seen in a given
ambient boundary chart and imaginary-coordinate interval. -/
def boundaryCircleAngularPatch
    {X : Type*} [TopologicalSpace X] (C : Set X) (j : Circle ≃ₜ C)
    (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) : Set Circle :=
  {t | (j t).val ∈ e.source ∧ (e (j t).val).im ∈ I}

/-- This boundary-circle arc is open in the original parametrizing circle. -/
theorem isOpen_boundaryCircleAngularPatch
    {X : Type*} [TopologicalSpace X] (C : Set X) (j : Circle ≃ₜ C)
    (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) (hI : IsOpen I) :
    IsOpen (boundaryCircleAngularPatch C j e I) := by
  exact (e.isOpen_inter_preimage (hI.preimage Complex.continuous_im)).preimage
    (continuous_subtype_val.comp j.continuous)

/-- The imaginary coordinate of the actual core chart parametrizes its
local boundary arc. Inverse points use that same core chart, ensuring
the exact seam agreement required for disk attachment. -/
def boundaryCircleAngularHomeomorph
    {X : Type*} [TopologicalSpace X] (S C : Set X) (j : Circle ≃ₜ C)
    (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hC : ∀ x ∈ e.source, x ∈ frontier S ↔ x ∈ C)
    (haxis : ∀ y ∈ I, Complex.mk 0 y ∈ e.target) :
    boundaryCircleAngularPatch C j e I ≃ₜ I := by
  have hinvC (y : I) : e.symm (Complex.mk 0 y.val) ∈ C := by
    have hsrc := e.map_target (haxis y.val y.property)
    apply (hC _ hsrc).mp
    apply (closure_frontier_of_local_right_halfplane e S hS _ hsrc).2.mpr
    rw [e.right_inv (haxis y.val y.property)]
  have hinvp (y : I) :
      j.symm ⟨e.symm (Complex.mk 0 y.val),hinvC y⟩ ∈ boundaryCircleAngularPatch C j e I := by
    constructor
    · rw [j.apply_symm_apply]
      exact e.map_target (haxis y.val y.property)
    · rw [j.apply_symm_apply,e.right_inv (haxis y.val y.property)]
      exact y.property
  exact {
    toFun := fun t => ⟨(e (j t.val).val).im,t.property.2⟩
    invFun := fun y => ⟨j.symm ⟨e.symm (Complex.mk 0 y.val),hinvC y⟩,hinvp y⟩
    left_inv := by
      intro t
      apply Subtype.ext
      apply j.injective
      apply Subtype.ext
      rw [j.apply_symm_apply]
      have hzero : (e (j t.val).val).re = 0 :=
        (closure_frontier_of_local_right_halfplane e S hS _ t.property.1).2.mp
          ((hC _ t.property.1).mpr (j t.val).property)
      have hpoint : Complex.mk 0 (e (j t.val).val).im = e (j t.val).val :=
        Complex.ext hzero.symm rfl
      change e.symm (Complex.mk 0 (e (j t.val).val).im) = (j t.val).val
      rw [hpoint,e.left_inv t.property.1]
    right_inv := by
      intro y
      apply Subtype.ext
      change (e (j (j.symm ⟨e.symm (Complex.mk 0 y.val),hinvC y⟩)).val).im = y.val
      rw [j.apply_symm_apply,e.right_inv (haxis y.val y.property)]
    continuous_toFun := by
      have hc : Continuous (fun t : boundaryCircleAngularPatch C j e I =>
          e (j t.val).val) :=
        e.continuousOn.comp_continuous
          (continuous_subtype_val.comp (j.continuous.comp continuous_subtype_val))
          (fun t => t.property.1)
      exact (Complex.continuous_im.comp hc).subtype_mk (fun t => t.property.2)
    continuous_invFun := by
      have haxiscont : Continuous (fun y : I => Complex.mk 0 y.val) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk continuous_subtype_val)
      have hc : Continuous (fun y : I => e.symm (Complex.mk 0 y.val)) :=
        e.continuousOn_symm.comp_continuous haxiscont (fun y => haxis y.val y.property)
      exact (j.symm.continuous.comp (hc.subtype_mk hinvC)).subtype_mk hinvp }

/-- The angular chart has exactly the chosen source arc and target
interval, and retains the imaginary coordinate of the original core chart. -/
theorem exists_boundaryCircleAngularCoordinate
    {X : Type*} [TopologicalSpace X] (S C : Set X) (j : Circle ≃ₜ C)
    (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) (hI : IsOpen I)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hC : ∀ x ∈ e.source, x ∈ frontier S ↔ x ∈ C)
    (haxis : ∀ y ∈ I, Complex.mk 0 y ∈ e.target)
    (t : boundaryCircleAngularPatch C j e I) :
    ∃ a : OpenPartialHomeomorph Circle ℝ,
      a.source = boundaryCircleAngularPatch C j e I ∧ a.target = I ∧
      ∀ s ∈ boundaryCircleAngularPatch C j e I, a s = (e (j s).val).im := by
  obtain ⟨a,has,hat,hav⟩ := exists_partial_chart_with_exact_regions
    (boundaryCircleAngularPatch C j e I) (isOpen_boundaryCircleAngularPatch C j e I hI)
    I hI (boundaryCircleAngularHomeomorph S C j e I hS hC haxis) t
  exact ⟨a,has,hat,fun s hs => hav ⟨s,hs⟩⟩

end MCWDClassification
#print axioms MCWDClassification.boundaryCircleAngularPatch
#print axioms MCWDClassification.isOpen_boundaryCircleAngularPatch
#print axioms MCWDClassification.boundaryCircleAngularHomeomorph
#print axioms MCWDClassification.exists_boundaryCircleAngularCoordinate
