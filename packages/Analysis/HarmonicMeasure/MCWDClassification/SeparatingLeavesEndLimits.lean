module
public import MCWDClassification.EndCurveSeparators
public import MCWDClassification.CompactConnectedCoverNeighborhood

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.SurfaceEnd

/-- The paper's curve-crossing contradiction, using a compact connected
neighbourhood of the two tail starting points and a separating whole leaf. -/
theorem no_separated_curve_tails_of_leaf_separators
    {X : Type*} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (p : DiscCover X) (u : X → ℝ)
    (e : SurfaceEnd X)
    (hsep : ∀ K : Set X, IsCompact K → IsConnected K →
      ∃ x, ∃ hc : IsCompact (levelComponent u x),
        Disjoint K (e.region (levelComponent u x) hc))
    {γ η : C(ℝ, X)} (hγ : TendsToEnd γ e) (hη : TendsToEnd η e)
    (T S a b : ℝ) (hab : a ≤ b)
    (hlo : ∀ t ≥ T, u (γ t) < a) (hhi : ∀ t ≥ S, b < u (η t)) : False := by
  obtain ⟨K, hK, hcK, hin⟩ := exists_compact_connected_cover_neighborhood p
    ({γ T, η S} : Set X) (isCompact_singleton.insert (γ T))
  have hγK : γ T ∈ K := interior_subset (hin (by simp))
  have hηK : η S ∈ K := interior_subset (hin (by simp))
  obtain ⟨x, hc, hd⟩ := hsep K hK hcK
  exact no_common_constant_separator_of_tail_bounds u hγ hη T S a b hab hlo hhi
    (levelComponent u x) hc (u x) (fun y hy => levelComponent_subset u x hy)
    (fun hy => disjoint_left.mp hd hγK hy)
    (fun hy => disjoint_left.mp hd hηK hy)

/-- Distinct finite coordinate limits cannot occur at the same end once
compact connected sets have separating level leaves. -/
theorem not_two_finite_limits_of_leaf_separators
    {X : Type*} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (p : DiscCover X) (u : X → ℝ)
    (e : SurfaceEnd X)
    (hsep : ∀ K : Set X, IsCompact K → IsConnected K →
      ∃ x, ∃ hc : IsCompact (levelComponent u x),
        Disjoint K (e.region (levelComponent u x) hc))
    {a b : ℝ} (hab : a < b)
    (ha : e.HasCurveLimit u (𝓝 a)) (hb : e.HasCurveLimit u (𝓝 b)) : False := by
  obtain ⟨γ, hγ, hga⟩ := ha
  obtain ⟨η, hη, heb⟩ := hb
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hga.eventually (eventually_lt_nhds ham))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (heb.eventually (eventually_gt_nhds hmb))
  exact no_separated_curve_tails_of_leaf_separators p u e hsep hγ hη
    T S ((a + b) / 2) ((a + b) / 2) le_rfl hT hS

/-- A finite coordinate limit and divergence to positive infinity cannot
occur at the same end under the separating-leaf conclusion. -/
theorem not_finite_and_infinite_limits_of_leaf_separators
    {X : Type*} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (p : DiscCover X) (u : X → ℝ)
    (e : SurfaceEnd X)
    (hsep : ∀ K : Set X, IsCompact K → IsConnected K →
      ∃ x, ∃ hc : IsCompact (levelComponent u x),
        Disjoint K (e.region (levelComponent u x) hc))
    {a : ℝ} (ha : e.HasCurveLimit u (𝓝 a))
    (hb : e.HasCurveLimit u atTop) : False := by
  obtain ⟨γ, hγ, hga⟩ := ha
  obtain ⟨η, hη, heb⟩ := hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hga.eventually (eventually_lt_nhds (show a < a + 1 by linarith)))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (heb.eventually (eventually_gt_atTop (a + 1)))
  exact no_separated_curve_tails_of_leaf_separators p u e hsep hγ hη
    T S (a + 1) (a + 1) le_rfl hT hS

end MCWDClassification.SurfaceEnd
