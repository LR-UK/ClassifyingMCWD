module
public import MCWDClassification.EndCurveLimits
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A continuous curve starting inside a set and later outside it
crosses its frontier after the starting time. -/
theorem curve_crosses_frontier_after
    {X : Type*} [TopologicalSpace X] (γ : C(ℝ, X))
    (Q : Set X) (t₀ : ℝ) (hstart : γ t₀ ∈ interior Q)
    (hexit : ∃ t ≥ t₀, γ t ∉ Q) :
    ∃ t ≥ t₀, γ t ∈ frontier Q := by
  by_contra hn
  push Not at hn
  let S := γ '' Ici t₀
  have hc : IsPreconnected S := isPreconnected_Ici.image γ γ.continuous.continuousOn
  have hcover : S ⊆ interior Q ∪ interior Qᶜ := by
    rintro y ⟨t, ht, rfl⟩
    rw [← compl_frontier_eq_union_interior]
    exact hn t ht
  have hdis : Disjoint (interior Q) (interior Qᶜ) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (interior_subset hy) (interior_subset hx)
  have hsub : S ⊆ interior Q := hc.subset_left_of_subset_union
    isOpen_interior isOpen_interior hdis hcover
    ⟨γ t₀, ⟨t₀, le_rfl, rfl⟩, hstart⟩
  obtain ⟨t, ht, hout⟩ := hexit
  exact hout (interior_subset (hsub ⟨t, ht, rfl⟩))

namespace SurfaceEnd

/-- An end-approaching curve crosses every compact neighbourhood of its
point at the prescribed starting time. No topology on the end space is used. -/
theorem TendsToEnd.crosses_compact_frontier
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : C(ℝ, X)} {e : SurfaceEnd X} (hγ : TendsToEnd γ e)
    (Q : Set X) (hQ : IsCompact Q) (t₀ : ℝ) (hstart : γ t₀ ∈ interior Q) :
    ∃ t ≥ t₀, γ t ∈ frontier Q := by
  apply curve_crosses_frontier_after γ Q t₀ hstart
  obtain ⟨t, ht, hte⟩ := ((eventually_ge_atTop t₀).and (hγ Q hQ)).exists
  exact ⟨t, ht, e.region_subset_compl Q hQ hte⟩

end SurfaceEnd
end MCWDClassification
