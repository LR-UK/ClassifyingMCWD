module
public import MCWDClassification.AmbientHalfPlaneClosureCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The actual compact-core side of a rectangular boundary chart. -/
def coreHalfRectanglePatch
    {X : Type*} [TopologicalSpace X]
    (S : Set X) (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) (a : ℝ) :
    Set (closure S) :=
  {x | x.val ∈ e.source ∧ (e x.val).re < a ∧ (e x.val).im ∈ I}

/-- This half-rectangle is relatively open in the actual core, including
its points on the geometric boundary. -/
theorem isOpen_coreHalfRectanglePatch
    {X : Type*} [TopologicalSpace X]
    (S : Set X) (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) (a : ℝ) (hI : IsOpen I) :
    IsOpen (coreHalfRectanglePatch S e I a) := by
  have ht : IsOpen {z : ℂ | z.re < a ∧ z.im ∈ I} :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (hI.preimage Complex.continuous_im)
  exact (e.isOpen_inter_preimage ht).preimage continuous_subtype_val

/-- Restrict the supplied ambient half-plane coordinate to the actual
closed core and a rectangle inside its target. This constructs the
core-side seam coordinates without assuming any chart on the filled space. -/
def coreHalfRectangleHomeomorph
    {X : Type*} [TopologicalSpace X]
    (S : Set X) (e : OpenPartialHomeomorph X ℂ) (I : Set ℝ) (a : ℝ)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hrect : {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I} ⊆ e.target) :
    coreHalfRectanglePatch S e I a ≃ₜ
      {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I} := by
  have hcl := fun x hx => (closure_frontier_of_local_right_halfplane e S hS x hx).1
  have hinv (z : {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I}) :
      e.symm z.val ∈ closure S := by
    apply (hcl _ (e.map_target (hrect z.property))).mpr
    rw [e.right_inv (hrect z.property)]
    exact z.property.1
  have hinvp (z : {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I}) :
      (⟨e.symm z.val,hinv z⟩ : closure S) ∈ coreHalfRectanglePatch S e I a := by
    refine ⟨e.map_target (hrect z.property),?_⟩
    change (e (e.symm z.val)).re < a ∧ (e (e.symm z.val)).im ∈ I
    rw [e.right_inv (hrect z.property)]
    exact z.property.2
  exact {
    toFun := fun x => ⟨e x.val.val,(hcl _ x.property.1).mp x.val.property,x.property.2⟩
    invFun := fun z => ⟨⟨e.symm z.val,hinv z⟩,hinvp z⟩
    left_inv := fun x => Subtype.ext (Subtype.ext (e.left_inv x.property.1))
    right_inv := fun z => Subtype.ext (e.right_inv (hrect z.property))
    continuous_toFun := by
      have hc : Continuous (fun x : coreHalfRectanglePatch S e I a => e x.val.val) :=
        e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property.1)
      exact hc.subtype_mk (fun x =>
        ⟨(hcl _ x.property.1).mp x.val.property,x.property.2⟩)
    continuous_invFun := by
      have hc : Continuous (fun z : {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I} =>
          e.symm z.val) :=
        e.continuousOn_symm.comp_continuous continuous_subtype_val
          (fun z => hrect z.property)
      exact (hc.subtype_mk hinv).subtype_mk hinvp }

end MCWDClassification
#print axioms MCWDClassification.coreHalfRectanglePatch
#print axioms MCWDClassification.isOpen_coreHalfRectanglePatch
#print axioms MCWDClassification.coreHalfRectangleHomeomorph
