module
public import MCWDClassification.Prop52WindingFilledHull
public import MCWDClassification.Prop52InversePlaneQuotientEmbedding

@[expose] public section
open Set Function Metric unitInterval AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The actual negatively winding real loop places zero inside the inverse
quotient's unit-circle hull. No Jordan index theorem is assumed. -/
theorem prop52_inverse_quotient_unit_circle_separation
    (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ)
    (hes : e.source = univ) (t : ℝ) (p : ℂ → ℂ)
    (hcomm : ∀ s : ℝ, ∃ b : B, (b : ℂ) = p (s : ℂ) ∧
      e b = translationExp t (s : ℂ))
    (γ : C(I,ℂ)) (hγ : ∀ s, γ s = p ((t*(s : ℝ) : ℝ) : ℂ))
    (hcl : γ 0 = γ 1) (hne : ∀ s, γ s ≠ 0)
    (hw : RiemannDynamics.windingNumber γ 0 ≠ 0) :
    (0 : ℂ) ∈ TauCeti.filledHull ((fun w : ℂ => (e.symm w : ℂ)) '' sphere (0 : ℂ) 1) := by
  have hmem : (0 : ℂ) ∈ TauCeti.filledHull (Set.range γ) :=
    prop52_mem_filledHull_of_winding_ne_zero γ hcl 0 (by
      rintro ⟨s,hs⟩; exact hne s hs) hw
  apply TauCeti.filledHull_mono _ hmem
  rintro w ⟨s,rfl⟩
  obtain ⟨b,hb,heb⟩ := hcomm (t*(s : ℝ))
  refine ⟨translationExp t ((t*(s : ℝ) : ℝ) : ℂ),?_,?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_translationExp]
    simp
  · rw [←heb]
    have hbs : b ∈ e.source := by rw [hes]; trivial
    exact (congrArg Subtype.val (e.left_inv hbs)).trans (hb.trans (hγ s).symm)

/-- The base point of the SAME quotient is normalized at1 exactly. -/
theorem prop52_inverse_quotient_one
    (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ)
    (hes : e.source = univ) (b : B) (hb : (b : ℂ) = 1) (he : e b = 1) :
    (e.symm 1 : ℂ) = 1 := by
  calc
    (e.symm 1 : ℂ) = (e.symm (e b) : ℂ) := congrArg (fun w => (e.symm w : ℂ)) he.symm
    _ = (b : ℂ) := congrArg Subtype.val (e.left_inv (hes.symm ▸ mem_univ b))
    _ = 1 := hb
end MCWDClassification
