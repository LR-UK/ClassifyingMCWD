module
public import MCWDClassification.CanonicalOrientation.Topology.Homology.CompactSupport
public import MCWDClassification.IntegralOrientationGeneratorSigns

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry.Topology

namespace MCWDClassification

/-- Restriction of an integral relative class to a smaller closed support. -/
def integralClassRestriction {X : Type*} [TopologicalSpace X]
    (n : ℕ) {K L : Set X} (hLK : L ⊆ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Kᶜ Lᶜ from compl_subset_compl.mpr hLK)

/-- The local class at a point of its support. -/
def integralClassAt {X : Type*} [TopologicalSpace X]
    (n : ℕ) (K : Set X) (x : X) (hx : x ∈ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n ({x}ᶜ : Set X) :=
  integralClassRestriction n (singleton_subset_iff.mpr hx)

theorem integralClassRestriction_comp {X : Type*} [TopologicalSpace X]
    (n : ℕ) {K L M : Set X} (hLK : L ⊆ K) (hML : M ⊆ L)
    (a : integralRelativeHomology n Kᶜ) :
    integralClassRestriction n hML (integralClassRestriction n hLK a) =
      integralClassRestriction n (hML.trans hLK) a :=
  (LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id X) (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) Kᶜ Lᶜ from compl_subset_compl.mpr hLK)
    (show MapsTo (ContinuousMap.id X) Lᶜ Mᶜ from compl_subset_compl.mpr hML)) a).symm

theorem integralClassAt_restrict {X : Type*} [TopologicalSpace X]
    (n : ℕ) {K L : Set X} (hLK : L ⊆ K) (x : X) (hx : x ∈ L)
    (a : integralRelativeHomology n Kᶜ) :
    integralClassAt n L x hx (integralClassRestriction n hLK a) =
      integralClassAt n K x (hLK hx) a :=
  integralClassRestriction_comp n hLK (singleton_subset_iff.mpr hx) a

/-- Local integral homology classes realized by a single relative class on
a compact neighbourhood of each point in the specified open region.
This is the local compatibility condition used in the fundamental-class theorem. -/
def LocallyRealizedIntegralClasses {X : Type*} [TopologicalSpace X]
    (n : ℕ) (μ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X)) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧
    ∃ a : integralRelativeHomology n Kᶜ, ∀ y (hy : y ∈ K),
      integralClassAt n K y hy a = μ y

/-- Agreement of two locally realized families is open. -/
theorem isOpen_integralClass_agreement
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (μ ν : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X)) (U : Set X)
    (hμ : LocallyRealizedIntegralClasses n μ U)
    (hν : LocallyRealizedIntegralClasses n ν U) :
    IsOpen {x | x ∈ U ∧ μ x = ν x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨A,hAc,hxA,hAU,a,ha⟩ := hμ x hx.1
  obtain ⟨B,hBc,hxB,_hBU,b,hb⟩ := hν x hx.1
  let K := A ∩ B
  have hxK : x ∈ K := ⟨interior_subset hxA,interior_subset hxB⟩
  have hxKi : x ∈ interior K := by
    change x ∈ interior (A ∩ B)
    rw [interior_inter]
    exact ⟨hxA,hxB⟩
  let aK := integralClassRestriction n (show K ⊆ A from inter_subset_left) a
  let bK := integralClassRestriction n (show K ⊆ B from inter_subset_right) b
  have haK (y : X) (hy : y ∈ K) : integralClassAt n K y hy aK = μ y := by
    dsimp only [aK]
    rw [integralClassAt_restrict]
    exact ha y hy.1
  have hbK (y : X) (hy : y ∈ K) : integralClassAt n K y hy bK = ν y := by
    dsimp only [bK]
    rw [integralClassAt_restrict]
    exact hb y hy.2
  have hzero : integralClassAt n K x hxK (aK - bK) = 0 := by
    rw [map_sub,haK,hbK,hx.2,sub_self]
  obtain ⟨L,_hLc,hxL,_hLU,hKL⟩ :=
    exists_compact_neighborhood_relative_restriction_eq_zero
      n K univ x hxK isOpen_univ (mem_univ x) (aK - bK) hzero
  refine ⟨interior K ∩ interior L,?_,isOpen_interior.inter isOpen_interior,⟨hxKi,hxL⟩⟩
  intro y hy
  have hyK : y ∈ K := interior_subset hy.1
  have hyL : y ∈ L := interior_subset hy.2
  refine ⟨hAU hyK.1,?_⟩
  apply sub_eq_zero.mp
  have hyKL : y ∈ K ∩ L := ⟨hyK,hyL⟩
  have heq := congrArg (fun c => integralClassAt n (K ∩ L) y hyKL c) hKL
  change integralClassAt n (K ∩ L) y hyKL
      (integralClassRestriction n inter_subset_left (aK - bK)) =
    integralClassAt n (K ∩ L) y hyKL 0 at heq
  rw [integralClassAt_restrict,map_zero,map_sub,haK,hbK] at heq
  exact heq

/-- Negating a locally realized family preserves local realization. -/
theorem LocallyRealizedIntegralClasses.neg
    {X : Type*} [TopologicalSpace X] (n : ℕ)
    (μ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X)) (U : Set X)
    (hμ : LocallyRealizedIntegralClasses n μ U) :
    LocallyRealizedIntegralClasses n (fun x => -μ x) U := by
  intro x hx
  obtain ⟨K,hK,hxK,hKU,a,ha⟩ := hμ x hx
  refine ⟨K,hK,hxK,hKU,-a,?_⟩
  intro y hy
  rw [map_neg,ha]

/-- On a connected overlap, two locally realized integral generator
families agree everywhere, or differ everywhere by a single sign. -/
theorem single_sign_of_locally_realized_integral_generators
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (μ ν : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X)) (U : Set X)
    (hU : IsPreconnected U)
    (hμ : LocallyRealizedIntegralClasses n μ U)
    (hν : LocallyRealizedIntegralClasses n ν U)
    (hgμ : ∀ x ∈ U, Bijective (fun k : ℤ => k • μ x))
    (hgν : ∀ x ∈ U, Bijective (fun k : ℤ => k • ν x)) :
    (∀ x ∈ U, μ x = ν x) ∨ (∀ x ∈ U, μ x = -ν x) :=
  single_sign_of_open_generator_agreement _ μ ν U hU hgμ hgν
    (isOpen_integralClass_agreement n μ ν U hμ hν)
    (isOpen_integralClass_agreement n μ (fun x => -ν x) U hμ (hν.neg n ν U))

end MCWDClassification
#print axioms MCWDClassification.integralClassRestriction
#print axioms MCWDClassification.integralClassAt
#print axioms MCWDClassification.integralClassRestriction_comp
#print axioms MCWDClassification.integralClassAt_restrict
#print axioms MCWDClassification.LocallyRealizedIntegralClasses
#print axioms MCWDClassification.isOpen_integralClass_agreement
#print axioms MCWDClassification.LocallyRealizedIntegralClasses.neg
#print axioms MCWDClassification.single_sign_of_locally_realized_integral_generators
