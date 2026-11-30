module
public import MCWDClassification.Prop52InverseQuotientUnitCircle

@[expose] public section
open Set Function Metric unitInterval AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The winding of an actual horizontal loop gives essentiality of the
corresponding radius circle of its constructed inverse quotient. -/
theorem prop52_inverse_quotient_horizontal_circle_separation
    (B : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph B ℂ)
    (hes : e.source = univ) (t : ℝ) (p : ℂ → ℂ) (ζ : ℂ)
    (hcomm : ∀ s : ℝ, ∃ b : B, (b : ℂ) = p (ζ+(s : ℂ)) ∧
      e b = translationExp t (ζ+(s : ℂ)))
    (γ : C(I,ℂ)) (hγ : ∀ s, γ s = p (ζ+((t*(s : ℝ) : ℝ) : ℂ)))
    (hcl : γ 0 = γ 1) (hne : ∀ s, γ s ≠ 0)
    (hw : RiemannDynamics.windingNumber γ 0 ≠ 0) :
    (0 : ℂ) ∈ TauCeti.filledHull ((fun w : ℂ => (e.symm w : ℂ)) ''
      sphere (0 : ℂ) (Real.exp (-(2*Real.pi/t)*ζ.im))) := by
  have hmem : (0 : ℂ) ∈ TauCeti.filledHull (Set.range γ) :=
    prop52_mem_filledHull_of_winding_ne_zero γ hcl 0 (by
      rintro ⟨s,hs⟩; exact hne s hs) hw
  apply TauCeti.filledHull_mono _ hmem
  rintro w ⟨s,rfl⟩
  obtain ⟨b,hb,heb⟩ := hcomm (t*(s : ℝ))
  refine ⟨translationExp t (ζ+((t*(s : ℝ) : ℝ) : ℂ)),?_,?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_translationExp]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  · rw [←heb]
    have hbs : b ∈ e.source := by rw [hes]; trivial
    exact (congrArg Subtype.val (e.left_inv hbs)).trans (hb.trans (hγ s).symm)
end MCWDClassification
