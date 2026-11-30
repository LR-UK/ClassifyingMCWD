module
public import MCWDClassification.CanonicalOrientation.Topology.Homology.LocalHomology
public import MCWDClassification.IntegralOrientationLocalCompatibility

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace MCWDClassification

/-- Inclusion of an open subspace takes the complement of a compact support
into the complement of its image. -/
theorem openSubset_support_complement_mapsTo
    {X : Type*} [TopologicalSpace X] (U : Set X) (K : Set U) :
    MapsTo (singularSubspaceInclusion U) Kᶜ (Subtype.val '' K)ᶜ := by
  intro x hx
  rintro ⟨y,hy,heq⟩
  exact hx ((Subtype.ext heq : y = x) ▸ hy)

/-- The intrinsic orientation family of an open subspace, viewed through
the actual open-neighbourhood local-homology isomorphism. -/
def integralOpenSubsetFamily
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (U : Set X) (hU : IsOpen U)
    (μ : ∀ x : U, integralLocalHomology n x) :
    ∀ x : X, integralLocalHomology n x := by
  classical
  exact fun x => if hx : x ∈ U then
    (integralLocalHomologyNeighborhoodIso n x U hU hx).hom.hom (μ ⟨x,hx⟩)
  else 0

/-- Relative-class restriction and open inclusion give the same local class
as intrinsic restriction followed by the neighbourhood isomorphism. -/
theorem integralClassAt_openSubset_map
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (U : Set X) (hU : IsOpen U) (K : Set U)
    (a : integralRelativeHomology n Kᶜ) (y : U) (hy : y ∈ K) :
    integralClassAt n (Subtype.val '' K) y.val ⟨y,hy,rfl⟩
        (integralRelativeHomologyMap n (singularSubspaceInclusion U)
          (openSubset_support_complement_mapsTo U K) a) =
      (integralLocalHomologyNeighborhoodIso n y.val U hU y.property).hom.hom
        (integralClassAt n K y hy a) := by
  have h1 := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (singularSubspaceInclusion U) (ContinuousMap.id X)
    (openSubset_support_complement_mapsTo U K)
    (show MapsTo (ContinuousMap.id X) (Subtype.val '' K)ᶜ ({y.val}ᶜ : Set X) from
      compl_subset_compl.mpr (singleton_subset_iff.mpr ⟨y,hy,rfl⟩))) a
  have h2 := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id U) (singularSubspaceInclusion U)
    (show MapsTo (ContinuousMap.id U) Kᶜ ({y}ᶜ : Set U) from
      compl_subset_compl.mpr (singleton_subset_iff.mpr hy))
    (neighborhoodPointComplement_mapsTo y.val U y.property)) a
  exact h1.symm.trans h2

theorem integralOpenSubsetFamily_is_generator
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (U : Set X) (hU : IsOpen U)
    (μ : ∀ x : U, integralLocalHomology n x)
    (hμ : ∀ x, Bijective (fun k : ℤ => k • μ x))
    (x : X) (hx : x ∈ U) :
    Bijective (fun k : ℤ => k • integralOpenSubsetFamily n U hU μ x) := by
  have h := (integralLocalHomologyNeighborhoodIso n x U hU hx).toLinearEquiv.bijective.comp
    (hμ ⟨x,hx⟩)
  simpa only [integralOpenSubsetFamily,dite_eq_left hx,Function.comp_def,CategoryTheory.Iso.toLinearEquiv_apply,map_zsmul] using h

/-- Local realizations in the open subspace give local realizations on
the same region of the ambient surface. -/
theorem integralOpenSubsetFamily_locally_realized
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (U : Set X) (hU : IsOpen U)
    (μ : ∀ x : U, integralLocalHomology n x)
    (hμ : LocallyRealizedIntegralClasses n μ univ) :
    LocallyRealizedIntegralClasses n (integralOpenSubsetFamily n U hU μ) U := by
  intro x hx
  let xU : U := ⟨x,hx⟩
  obtain ⟨K,hKc,hxK,_hKU,a,ha⟩ := hμ xU (mem_univ xU)
  let L : Set X := Subtype.val '' K
  have hLc : IsCompact L := hKc.image continuous_subtype_val
  have hLU : L ⊆ U := by
    rintro y ⟨z,_hz,rfl⟩
    exact z.property
  have hxL : x ∈ interior L := by
    exact interior_maximal (image_mono interior_subset)
      (hU.isOpenMap_subtype_val _ isOpen_interior) ⟨xU,hxK,rfl⟩
  let b := integralRelativeHomologyMap n (singularSubspaceInclusion U)
    (openSubset_support_complement_mapsTo U K) a
  refine ⟨L,hLc,hxL,hLU,b,?_⟩
  rintro y ⟨z,hz,rfl⟩
  rw [show integralClassAt n L z.val _ b =
      (integralLocalHomologyNeighborhoodIso n z.val U hU z.property).hom.hom
        (integralClassAt n K z hz a) from integralClassAt_openSubset_map n U hU K a z hz]
  rw [ha z hz]
  simp only [integralOpenSubsetFamily,dite_eq_left z.property]

end MCWDClassification
#print axioms MCWDClassification.openSubset_support_complement_mapsTo
#print axioms MCWDClassification.integralOpenSubsetFamily
#print axioms MCWDClassification.integralClassAt_openSubset_map
#print axioms MCWDClassification.integralOpenSubsetFamily_is_generator
#print axioms MCWDClassification.integralOpenSubsetFamily_locally_realized
