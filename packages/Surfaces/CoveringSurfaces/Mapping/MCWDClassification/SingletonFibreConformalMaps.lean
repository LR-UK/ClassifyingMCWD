module
public import MCWDClassification.PlaneRestrictionMaps
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A fibre count of one on the entire target gives a genuine bijection of
these domains. Later uses must supply the count from the analytic degree
and ramification arguments; it is not inferred from connectivity alone. -/
theorem bijOn_of_fibre_encard_one {f : ℂ → ℂ} {U V : Set ℂ}
    (hm : MapsTo f U V) (hc : ∀ y ∈ V, (U ∩ f ⁻¹' {y}).encard = 1) : BijOn f U V := by
  refine ⟨hm, ?_, ?_⟩
  · intro x hx y hy hxy
    have hs := Set.encard_le_one_iff_subsingleton.mp (le_of_eq (hc (f x) (hm hx)))
    exact hs ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩
  · intro y hy
    obtain ⟨x, hx⟩ := Set.nonempty_of_encard_ne_zero (by rw [hc y hy]; exact one_ne_zero)
    exact ⟨x, hx.1, hx.2⟩

/-- Package the degree-one/no-ramification conclusion as the same conformal
partial homeomorphism interface used elsewhere in this project. Both
complex holomorphic directions are retained explicitly, using Tau Ceti's
already checked inverse theorem. -/
theorem exists_conformal_equivalence_of_fibre_encard_one
    {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, (U ∩ f ⁻¹' {y}).encard = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = V ∧
      (e : ℂ → ℂ) = f ∧ DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm V := by
  have hb := bijOn_of_fibre_encard_one hm hc
  let e := hf.toOpenPartialHomeomorph hU hb.injOn
  refine ⟨e, hf.toOpenPartialHomeomorph_source hU hb.injOn, ?_,
    hf.toOpenPartialHomeomorph_coe hU hb.injOn, ?_, ?_⟩
  · exact (hf.toOpenPartialHomeomorph_target hU hb.injOn).trans hb.image_eq
  · simpa only [e, hf.toOpenPartialHomeomorph_coe hU hb.injOn] using hf
  · simpa only [hb.image_eq] using
      hf.differentiableOn_toOpenPartialHomeomorph_symm hU hb.injOn

/-- The induced homeomorphism and its inverse are holomorphic as maps of
the actual open submanifolds, for the later hyperbolic-distance argument. -/
theorem exists_holomorphic_homeomorph_of_fibre_encard_one
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, ((U : Set ℂ) ∩ f ⁻¹' {y}).encard = 1) :
    ∃ e : U ≃ₜ V, (∀ x, (e x : ℂ) = f x) ∧
      MDifferentiable (M := U) (M' := V) 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable (M := V) (M' := U) 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  have hb := bijOn_of_fibre_encard_one hm hc
  let e : U ≃ₜ V := hf.toHomeomorphOfBijOn U.isOpen hb
  have he : (e : U → V) = (hm.restrict f U V : U → V) := by
    funext x
    apply Subtype.ext
    exact hf.toHomeomorphOfBijOn_apply U.isOpen hb x
  refine ⟨e, fun x => hf.toHomeomorphOfBijOn_apply U.isOpen hb x, ?_, ?_⟩
  · rw [he]
    exact plane_restriction_mdifferentiable U V hm hf
  · apply (mdifferentiable_subtypeVal_comp_iff U _).mp
    have hfun : (Subtype.val : U → ℂ) ∘ e.symm =
        fun y : V => Function.invFunOn f U y := by
      funext y
      exact hf.toHomeomorphOfBijOn_symm_apply U.isOpen hb y
    rw [hfun]
    intro y
    apply mdifferentiableAt_subtype_iff.mpr
    have hi : DifferentiableOn ℂ (Function.invFunOn f U) (V : Set ℂ) := by
      rw [← hb.image_eq]
      exact hf.invFunOn U.isOpen hb.injOn
    exact ((hi y y.property).differentiableAt (V.isOpen.mem_nhds y.property)).mdifferentiableAt

end MCWDClassification
