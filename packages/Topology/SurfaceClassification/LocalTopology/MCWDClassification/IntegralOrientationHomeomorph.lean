module
public import MCWDClassification.CanonicalOrientation.Topology.Homology.RelativeHomeomorphism
public import MCWDClassification.IntegralOrientationLocalCompatibility

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace MCWDClassification
universe u

theorem homeomorph_support_complement_mapsTo
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (K : Set X) : MapsTo e Kᶜ (e '' K)ᶜ := by
  intro x hx
  rintro ⟨z,hz,heq⟩
  exact hx ((e.injective heq) ▸ hz)

/-- Relative transport by a homeomorphism and restriction to a local class
commute on the actual source and target supports. -/
theorem integralClassAt_homeomorph_map
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y) (K : Set X)
    (a : integralRelativeHomology n Kᶜ) (y : Y)
    (hy : y ∈ e '' K) (hxK : e.symm y ∈ K) :
    (integralLocalHomologyHomeomorphIso n e.symm y).hom.hom
        (integralClassAt n (e '' K) y hy
          (integralRelativeHomologyMap n ⟨e,e.continuous⟩
            (homeomorph_support_complement_mapsTo e K) a)) =
      integralClassAt n K (e.symm y) hxK a := by
  let F : C(X,Y) := ⟨e,e.continuous⟩
  let G : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let hF : MapsTo F Kᶜ (e '' K)ᶜ := homeomorph_support_complement_mapsTo e K
  let hp : MapsTo (ContinuousMap.id Y) (e '' K)ᶜ ({y}ᶜ : Set Y) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hy)
  let hG : MapsTo G ({y}ᶜ : Set Y) ({e.symm y}ᶜ : Set X) :=
    fun _ hz => e.symm.injective.ne hz
  let hKp : MapsTo (ContinuousMap.id X) Kᶜ ({e.symm y}ᶜ : Set X) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hxK)
  have h1 := LinearMap.congr_fun
    (integralRelativeHomologyMap_comp n F (ContinuousMap.id Y) hF hp) a
  have h2 := LinearMap.congr_fun
    (integralRelativeHomologyMap_comp n ((ContinuousMap.id Y).comp F) G (hp.comp hF) hG) a
  change integralRelativeHomologyMap n G hG
      (integralRelativeHomologyMap n (ContinuousMap.id Y) hp
        (integralRelativeHomologyMap n F hF a)) =
    integralRelativeHomologyMap n (ContinuousMap.id X) hKp a
  calc
    _ = integralRelativeHomologyMap n G hG
        (integralRelativeHomologyMap n ((ContinuousMap.id Y).comp F) (hp.comp hF) a) :=
      congrArg (integralRelativeHomologyMap n G hG) h1.symm
    _ = integralRelativeHomologyMap n (G.comp ((ContinuousMap.id Y).comp F))
        (hG.comp (hp.comp hF)) a := h2.symm
    _ = _ := by
      have hid : G.comp ((ContinuousMap.id Y).comp F) = ContinuousMap.id X := by
        ext x
        exact e.symm_apply_apply x
      have hsame (k : C(X,X)) (hk : MapsTo k Kᶜ ({e.symm y}ᶜ : Set X))
          (h : k = ContinuousMap.id X) :
          integralRelativeHomologyMap n k hk a =
            integralRelativeHomologyMap n (ContinuousMap.id X) hKp a := by
        subst k
        rfl
      exact hsame _ _ hid

/-- Coherent local integral generator families transport through an actual
homeomorphism. This will identify the original open core with the complement
of the disks in its finite filling. -/
theorem exists_integral_generator_family_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y)
    (μ : ∀ x : X, integralLocalHomology n x)
    (hμ : LocallyRealizedIntegralClasses n μ univ)
    (hgμ : ∀ x, Bijective (fun k : ℤ => k • μ x)) :
    ∃ ν : ∀ y : Y, integralLocalHomology n y,
      LocallyRealizedIntegralClasses n ν univ ∧
      ∀ y, Bijective (fun k : ℤ => k • ν y) := by
  let ν : ∀ y : Y, integralLocalHomology n y := fun y =>
    (integralLocalHomologyHomeomorphIso n e.symm y).inv.hom (μ (e.symm y))
  refine ⟨ν,?_,?_⟩
  · intro y _hy
    obtain ⟨K,hKc,hyK,_hKU,a,ha⟩ := hμ (e.symm y) (mem_univ _)
    let L := e '' K
    have hLc : IsCompact L := hKc.image e.continuous
    have hyL : y ∈ interior L :=
      interior_maximal (image_mono interior_subset)
        (e.isOpenMap _ isOpen_interior)
        ⟨e.symm y,hyK,e.apply_symm_apply y⟩
    let b := integralRelativeHomologyMap n ⟨e,e.continuous⟩
      (homeomorph_support_complement_mapsTo e K) a
    refine ⟨L,hLc,hyL,subset_univ L,b,?_⟩
    intro z hz
    have hzK : e.symm z ∈ K := by
      obtain ⟨x,hx,rfl⟩ := hz
      simpa only [Homeomorph.symm_apply_apply] using hx
    let I := integralLocalHomologyHomeomorphIso n e.symm z
    have hI : I.hom.hom (I.inv.hom (μ (e.symm z))) = μ (e.symm z) :=
      congrArg (fun f => f.hom (μ (e.symm z))) I.inv_hom_id
    apply I.toLinearEquiv.injective
    change I.hom.hom (integralClassAt n L z hz b) =
      I.hom.hom (I.inv.hom (μ (e.symm z)))
    rw [hI]
    exact (integralClassAt_homeomorph_map n e K a z hz hzK).trans (ha _ hzK)
  · intro y
    have h := (integralLocalHomologyHomeomorphIso n e.symm y).symm.toLinearEquiv.bijective.comp
      (hgμ (e.symm y))
    change Bijective (fun k : ℤ =>
      (integralLocalHomologyHomeomorphIso n e.symm y).inv.hom (k • μ (e.symm y))) at h
    simpa only [map_zsmul] using h

end MCWDClassification
#print axioms MCWDClassification.homeomorph_support_complement_mapsTo
#print axioms MCWDClassification.integralClassAt_homeomorph_map
#print axioms MCWDClassification.exists_integral_generator_family_homeomorph
