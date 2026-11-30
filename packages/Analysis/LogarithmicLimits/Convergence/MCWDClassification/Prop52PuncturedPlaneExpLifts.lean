module
public import MCWDClassification.Prop52PuncturedPlaneImage
public import BoundedWanderingDomains.Surfaces.HolomorphicLifting
public import BoundedWanderingDomains.Surfaces.SubtypeHolomorphic
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Complex AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A nowhere-zero entire function has an ENTIRE exponential lift, obtained
from the existing holomorphic covering-lift theorem and Mathlib's actual
exponential universal covering. -/
theorem exists_entire_exp_lift_of_nonvanishing_entire
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : ∀ z, f z ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z, Complex.exp (L z) = f z := by
  let X : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  let E : ℂ → X := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let F : ℂ → X := fun z => ⟨f z, hne z⟩
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := by
    apply (mdifferentiable_subtypeVal_comp_iff X E).mp
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Complex.exp
    exact Complex.differentiable_exp.mdifferentiable
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    apply (mdifferentiable_subtypeVal_comp_iff X F).mp
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
    exact hf.mdifferentiable
  have hcov : IsCoveringMap E := Complex.isCoveringMap_exp
  obtain ⟨L, _, hfac, hL⟩ := exists_holomorphic_lift hE hcov hF (0 : ℂ)
    (Complex.log (f 0)) (Subtype.ext (Complex.exp_log (hne 0)))
  refine ⟨L, ?_, ?_⟩
  · intro z
    exact (hL z).differentiableAt
  · intro z
    exact congrArg Subtype.val (congrFun hfac z)

/-- Continuous exponential lifts with a left inverse modulo periods are
actually injective. Uniqueness of lifts proves that the composition is a
single translate of identity; no lift-injectivity hypothesis is assumed. -/
theorem injective_of_continuous_exp_left_inverse
    (L M : ℂ → ℂ) (hL : Continuous L) (hM : Continuous M)
    (hcomp : ∀ z, Complex.exp (M (L z)) = Complex.exp z) : Injective L := by
  have hd : Complex.exp (M (L 0)) = 1 := by simpa using hcomp 0
  have heq : M ∘ L = fun z => z + M (L 0) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hM.comp hL)
      (continuous_id.add continuous_const) ?_ (0 : ℂ) (by simp)
    funext z
    apply Subtype.ext
    change Complex.exp (M (L z)) = Complex.exp (z + M (L 0))
    rw [hcomp, Complex.exp_add, hd, mul_one]
  intro x y hxy
  have h : x + M (L 0) = y + M (L 0) :=
    (congrFun heq x).symm.trans ((congrArg M hxy).trans (congrFun heq y))
  exact add_right_cancel h

/-- The nonvanishing injective C* map is ONTO C*, proved from the previously
checked image theorem. This premise is discharged before constructing an
inverse and its exponential lift. -/
theorem bijOn_punctured_plane_of_univalent_nonvanishing
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) (hne : ∀ z, z ≠ 0 → f z ≠ 0) :
    BijOn f ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := by
  obtain ⟨b, himage⟩ := image_univalent_punctured_plane_eq_compl_singleton f hf hi
  have hb : b = 0 := by
    by_contra hb
    have hzero : (0 : ℂ) ∈ ({b}ᶜ : Set ℂ) := fun h => hb (mem_singleton_iff.mp h).symm
    obtain ⟨z, hz, heq⟩ := himage.symm ▸ hzero
    exact hne z hz heq
  rw [hb] at himage
  refine ⟨fun z hz => hne z hz, hi, ?_⟩
  intro w hw
  exact himage.symm ▸ hw

/-- The actual punctured-plane inverse is holomorphic and nowhere zero.
Its existence follows from the proved surjectivity and the existing
univalent inverse chart API, not an additional inverse hypothesis. -/
theorem exists_holomorphic_inverse_univalent_nonvanishing_punctured_plane
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) (hne : ∀ z, z ≠ 0 → f z ≠ 0) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k ({0}ᶜ : Set ℂ) ∧
      (∀ y, y ≠ 0 → k y ≠ 0) ∧
      (∀ x, x ≠ 0 → k (f x) = x) ∧ (∀ y, y ≠ 0 → f (k y) = y) := by
  have hbij := bijOn_punctured_plane_of_univalent_nonvanishing f hf hi hne
  let e := hf.toOpenPartialHomeomorph isClosed_singleton.isOpen_compl hi
  have hs : e.source = ({0}ᶜ : Set ℂ) :=
    hf.toOpenPartialHomeomorph_source isClosed_singleton.isOpen_compl hi
  have ht : e.target = ({0}ᶜ : Set ℂ) := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target]
    exact hbij.image_eq
  have hfd : DifferentiableOn ℂ e.symm e.target := by
    have heimage : f '' ({0}ᶜ : Set ℂ) = e.target :=
      (hf.toOpenPartialHomeomorph_target isClosed_singleton.isOpen_compl hi).symm
    exact heimage ▸ hf.differentiableOn_toOpenPartialHomeomorph_symm isClosed_singleton.isOpen_compl hi
  refine ⟨e.symm, ht ▸ hfd, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ e.target := by rw [ht]; exact hy
    have hmem := e.map_target hy'
    rw [hs] at hmem
    exact hmem
  · intro x hx
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_apply] using e.left_inv (hs.symm ▸ hx)
  · intro y hy
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_apply] using e.right_inv (ht.symm ▸ hy)

end MCWDClassification
