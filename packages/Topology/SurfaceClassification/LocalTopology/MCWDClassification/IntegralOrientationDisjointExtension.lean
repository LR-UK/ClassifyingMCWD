module
public import MCWDClassification.IntegralOrientationLocalRestriction

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function DifferentialGeometry.Topology

namespace MCWDClassification

/-- Extend a coherent orientation family over pairwise disjoint chart
patches. Connected overlaps determine a single sign for each extension.
No orientation is assumed for the capped surface itself. -/
theorem exists_integral_generator_family_of_disjoint_extensions
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {ι : Type*} (n : ℕ) (U : Set X) (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hcover : U ∪ (⋃ i, V i) = univ)
    (hconn : ∀ i, IsPreconnected (V i ∩ U))
    (μ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X))
    (hμ : LocallyRealizedIntegralClasses n μ U)
    (hgμ : ∀ x ∈ U, Bijective (fun k : ℤ => k • μ x))
    (ν : ι → ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X))
    (hν : ∀ i, LocallyRealizedIntegralClasses n (ν i) (V i))
    (hgν : ∀ i x, x ∈ V i → Bijective (fun k : ℤ => k • ν i x)) :
    ∃ γ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X),
      LocallyRealizedIntegralClasses n γ univ ∧
      (∀ x, Bijective (fun k : ℤ => k • γ x)) ∧
      (∀ x ∈ U, γ x = μ x) := by
  classical
  have aligned (i : ι) :
      ∃ ω : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X),
        LocallyRealizedIntegralClasses n ω (V i) ∧
        (∀ x ∈ V i, Bijective (fun k : ℤ => k • ω x)) ∧
        (∀ x ∈ V i ∩ U, ω x = μ x) := by
    have hμ' := hμ.mono_open n μ ((hV i).inter hU) inter_subset_right
    have hν' := (hν i).mono_open n (ν i) ((hV i).inter hU) inter_subset_left
    rcases single_sign_of_locally_realized_integral_generators n μ (ν i)
      (V i ∩ U) (hconn i) hμ' hν'
      (fun x hx => hgμ x hx.2) (fun x hx => hgν i x hx.1) with h | h
    · exact ⟨ν i,hν i,hgν i,fun x hx => (h x hx).symm⟩
    · exact ⟨fun x => -ν i x,(hν i).neg n (ν i) (V i),
        fun x hx => bijective_zsmul_neg_of_bijective_zsmul (hgν i x hx),
        fun x hx => (h x hx).symm⟩
  choose ω hω hgω hωμ using aligned
  have patch (x : X) (hx : x ∉ U) : ∃ i, x ∈ V i := by
    have hxcover : x ∈ U ∪ (⋃ i, V i) := by rw [hcover]; exact mem_univ x
    exact mem_iUnion.mp (hxcover.resolve_left hx)
  let γ : ∀ x : X, integralRelativeHomology n ({x}ᶜ : Set X) := fun x =>
    if hx : x ∈ U then μ x else ω (Classical.choose (patch x hx)) x
  have hγμ (x : X) (hx : x ∈ U) : γ x = μ x := by
    simp only [γ,dite_eq_left hx]
  have hγω (i : ι) (x : X) (hx : x ∈ V i) : γ x = ω i x := by
    by_cases hxU : x ∈ U
    · exact (hγμ x hxU).trans (hωμ i x ⟨hx,hxU⟩).symm
    · have hj : x ∈ V (Classical.choose (patch x hxU)) :=
        Classical.choose_spec (patch x hxU)
      have hji : Classical.choose (patch x hxU) = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hd hne) hj hx
      simp only [γ,dite_eq_right hxU,hji]
  refine ⟨γ,?_,?_,hγμ⟩
  · intro x _hx
    by_cases hxU : x ∈ U
    · exact hμ.local_global n μ γ U (fun y hy => (hγμ y hy).symm) x hxU
    · obtain ⟨i,hi⟩ := patch x hxU
      exact (hω i).local_global n (ω i) γ (V i)
        (fun y hy => (hγω i y hy).symm) x hi
  · intro x
    by_cases hxU : x ∈ U
    · rw [hγμ x hxU]
      exact hgμ x hxU
    · obtain ⟨i,hi⟩ := patch x hxU
      rw [hγω i x hi]
      exact hgω i x hi

end MCWDClassification
#print axioms MCWDClassification.exists_integral_generator_family_of_disjoint_extensions
