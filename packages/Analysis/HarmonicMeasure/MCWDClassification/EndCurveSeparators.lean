module
public import MCWDClassification.EndCurveBoundaryCrossing

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification.SurfaceEnd

/-- A compact set separating a curve's starting point from its end is met
by the curve. Separation is expressed by the end's chosen component. -/
theorem TendsToEnd.crosses_compact_separator
    {X : Type*} [TopologicalSpace X]
    {γ : C(ℝ, X)} {e : SurfaceEnd X} (hγ : TendsToEnd γ e)
    (C : Set X) (hC : IsCompact C) (T : ℝ)
    (hstart : γ T ∉ e.region C hC) :
    ∃ t ≥ T, γ t ∈ C := by
  by_contra hn
  push Not at hn
  let S := γ '' Ici T
  have hc : IsPreconnected S := isPreconnected_Ici.image γ γ.continuous.continuousOn
  have hSC : S ⊆ Cᶜ := by
    rintro x ⟨t, ht, rfl⟩
    exact hn t ht
  obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop T).and (hγ C hC)).exists
  have hsub : S ⊆ connectedComponentIn Cᶜ (γ t) :=
    hc.subset_connectedComponentIn ⟨t, ht, rfl⟩ hSC
  apply hstart
  rw [e.region_eq_component C hC he]
  exact hsub ⟨T, le_rfl, rfl⟩

/-- Two tails with strictly separated coordinate values cannot both be
separated from their common end by one compact constant-coordinate set.
This is the crossing contradiction used after selecting a separating leaf. -/
theorem no_common_constant_separator_of_tail_bounds
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    {γ η : C(ℝ, X)} {e : SurfaceEnd X}
    (hγ : TendsToEnd γ e) (hη : TendsToEnd η e)
    (T S : ℝ) (a b : ℝ) (hab : a ≤ b)
    (hlo : ∀ t ≥ T, u (γ t) < a) (hhi : ∀ t ≥ S, b < u (η t))
    (C : Set X) (hC : IsCompact C) (c : ℝ)
    (hconstant : ∀ x ∈ C, u x = c)
    (hγstart : γ T ∉ e.region C hC) (hηstart : η S ∉ e.region C hC) :
    False := by
  obtain ⟨t, ht, htC⟩ := hγ.crosses_compact_separator C hC T hγstart
  obtain ⟨s, hs, hsC⟩ := hη.crosses_compact_separator C hC S hηstart
  have hca : c < a := (hconstant (γ t) htC) ▸ hlo t ht
  have hbc : b < c := (hconstant (η s) hsC) ▸ hhi s hs
  exact (not_lt_of_ge hab) (hbc.trans hca)

end MCWDClassification.SurfaceEnd
