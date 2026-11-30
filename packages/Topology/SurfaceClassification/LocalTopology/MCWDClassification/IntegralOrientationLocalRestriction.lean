module
public import MCWDClassification.IntegralOrientationLocalCompatibility
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry.Topology

namespace MCWDClassification

/-- Restrict local realization to an open subregion. -/
theorem LocallyRealizedIntegralClasses.mono_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (μ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X))
    {U V : Set X} (hμ : LocallyRealizedIntegralClasses n μ U)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    LocallyRealizedIntegralClasses n μ V := by
  intro x hx
  obtain ⟨K,_hKc,hxK,_hKU,a,ha⟩ := hμ x (hVU hx)
  obtain ⟨L,hLc,hxLi,hLK⟩ := exists_compact_between isCompact_singleton
    (isOpen_interior.inter hV) (singleton_subset_iff.mpr (And.intro hxK hx))
  have hLK' : L ⊆ K := fun y hy => interior_subset (hLK hy).1
  refine ⟨L,hLc,hxLi (mem_singleton x),fun y hy => (hLK hy).2,
    integralClassRestriction n hLK' a,?_⟩
  intro y hy
  rw [integralClassAt_restrict]
  exact ha y (hLK' hy)

/-- Replacing a family by an equal one on its region preserves realization. -/
theorem LocallyRealizedIntegralClasses.congr_on
    {X : Type*} [TopologicalSpace X]
    (n : ℕ) (μ ν : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X))
    (U : Set X) (hμ : LocallyRealizedIntegralClasses n μ U)
    (heq : ∀ x ∈ U, μ x = ν x) :
    LocallyRealizedIntegralClasses n ν U := by
  intro x hx
  obtain ⟨K,hK,hxK,hKU,a,ha⟩ := hμ x hx
  exact ⟨K,hK,hxK,hKU,a,fun y hy => (ha y hy).trans (heq y (hKU hy))⟩

/-- Realization on a region supplies the same local realizations for
a global family agreeing there; compact neighbourhoods remain inside the region. -/
theorem LocallyRealizedIntegralClasses.local_global
    {X : Type*} [TopologicalSpace X]
    (n : ℕ) (μ ν : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X))
    (U : Set X) (hμ : LocallyRealizedIntegralClasses n μ U)
    (heq : ∀ x ∈ U, μ x = ν x) (x : X) (hx : x ∈ U) :
    ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ (univ : Set X) ∧
      ∃ a : integralRelativeHomology n Kᶜ, ∀ y (hy : y ∈ K),
        integralClassAt n K y hy a = ν y := by
  obtain ⟨K,hK,hxK,hKU,a,ha⟩ := hμ x hx
  exact ⟨K,hK,hxK,subset_univ K,a,
    fun y hy => (ha y hy).trans (heq y (hKU hy))⟩

end MCWDClassification
#print axioms MCWDClassification.LocallyRealizedIntegralClasses.mono_open
#print axioms MCWDClassification.LocallyRealizedIntegralClasses.congr_on
#print axioms MCWDClassification.LocallyRealizedIntegralClasses.local_global
