module
public import MCWDClassification.HolomorphicLevelInterior

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- An open horizontal band, retaining its inherited complex manifold. -/
def openHorizontalBand (l r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{z | l < z.im ∧ z.im < r},
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)⟩

/-- A holomorphic coordinate that is injective on an open lifted band and
has the full horizontal-band image is a homeomorphism onto that band.
Inverse continuity follows from the existing holomorphic open mapping theorem. -/
theorem exists_horizontal_band_coordinate_homeomorph
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (A : TopologicalSpace.Opens unitDisc) (hi : InjOn q A)
    (l r : ℝ) (hlr : l < r)
    (him : q '' (A : Set unitDisc) = (openHorizontalBand l r : Set ℂ)) :
    ∃ E : A ≃ₜ openHorizontalBand l r, ∀ x : A, (E x : ℂ) = q x := by
  have hn : ¬ ∃ c : ℂ, ∀ x, q x = c := by
    rintro ⟨c, hc⟩
    have hmid : l < (l + r) / 2 ∧ (l + r) / 2 < r := by constructor <;> linarith
    have hzero : (⟨0, (l + r) / 2⟩ : ℂ) ∈ openHorizontalBand l r := hmid
    have hone : (⟨1, (l + r) / 2⟩ : ℂ) ∈ openHorizontalBand l r := hmid
    obtain ⟨x, _, hx⟩ := him.superset hzero
    obtain ⟨y, _, hy⟩ := him.superset hone
    have heq := congrArg Complex.re (hx.symm.trans ((hc x).trans ((hc y).symm.trans hy)))
    norm_num at heq
  have hm : ∀ x : A, q x ∈ openHorizontalBand l r := fun x =>
    him.subset (mem_image_of_mem q x.property)
  let F : A → openHorizontalBand l r := fun x => ⟨q x, hm x⟩
  have hF : Continuous F := (hq.continuous.comp continuous_subtype_val).subtype_mk hm
  have ho : IsOpenMap F :=
    ((disc_nonconstant_potential_isOpenMap q hq hn).comp A.isOpen.isOpenMap_subtype_val).subtype_mk hm
  have hb : Bijective F := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hi x.property y.property (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := him.superset y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨(Equiv.ofBijective F hb).toHomeomorphOfContinuousOpen hF ho, fun _ => rfl⟩

end MCWDClassification
