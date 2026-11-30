module
public import MCWDClassification.RadialStolzEndLimits
public import MCWDClassification.TruncatedGreenPotential
public import Mathlib.Topology.Order.AtTopBotIxx

@[expose] public section
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The radius filter is the upper-end filter on the ordered interval [0,1). -/
theorem radialApproach_eq_atTop : radialApproach = atTop := by
  have h := comap_coe_nhdsLT_of_Ioo_subset
    (s := Ico (0 : ℝ) 1) (b := 1) (fun x hx => hx.2)
    (fun _ => ⟨0, zero_lt_one, fun x hx => ⟨hx.1.le, hx.2⟩⟩)
  have he : (Subtype.val ⁻¹' Iio (1 : ℝ) : Set (Ico (0 : ℝ) 1)) = univ := by
    ext r
    simp [r.property.2]
  change comap Subtype.val (𝓝 (1 : ℝ)) = atTop
  simpa only [nhdsWithin, comap_inf, comap_principal, he, principal_univ,
    inf_top_eq] using h

namespace SurfaceEnd

/-- Uniqueness of an end approached along a nontrivial parameter filter. -/
theorem TendsToEndAlong.unique
    {A X : Type*} [TopologicalSpace X] {l : Filter A} [l.NeBot]
    {γ : A → X} {e d : SurfaceEnd X}
    (he : TendsToEndAlong γ l e) (hd : TendsToEndAlong γ l d) : e = d := by
  apply ext_regions
  intro K hK
  obtain ⟨a, ha, ha'⟩ := ((he K hK).and (hd K hK)).exists
  rw [e.region_eq_component K hK ha, d.region_eq_component K hK ha']

/-- A continuous radial path escaping compact sets approaches a unique end,
 directly in the radius filter used by the paper. -/
theorem existsUnique_end_of_escaping_radial_path
    {X : Type*} [TopologicalSpace X] (γ : C(Ico (0 : ℝ) 1, X))
    (hesc : ∀ K, IsCompact K → ∀ᶠ r in radialApproach, γ r ∉ K) :
    ∃! e : SurfaceEnd X, TendsToEndAlong γ radialApproach e := by
  rw [radialApproach_eq_atTop] at hesc ⊢
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  have htailconn (a : Ico (0 : ℝ) 1) : IsPreconnected (Ici a) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : Subtype.val '' Ici a = Ico (a : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property.2⟩
      · intro hx
        exact ⟨⟨x, a.property.1.trans hx.1, hx.2⟩, hx.1, rfl⟩
    rw [heq]
    exact isPreconnected_Ico
  let T : (K : Set X) → IsCompact K → Ico (0 : ℝ) 1 :=
    fun K hK => (eventually_atTop.mp (hesc K hK)).choose
  have hT (K : Set X) (hK : IsCompact K) : ∀ t ≥ T K hK, γ t ∉ K :=
    (eventually_atTop.mp (hesc K hK)).choose_spec
  have htail (K : Set X) (hK : IsCompact K) (t : Ico (0 : ℝ) 1) (ht : T K hK ≤ t) :
      γ t ∈ connectedComponentIn Kᶜ (γ (T K hK)) := by
    apply ((htailconn (T K hK)).image γ γ.continuous.continuousOn).subset_connectedComponentIn
      (show γ (T K hK) ∈ γ '' Ici (T K hK) from ⟨_, le_rfl, rfl⟩)
      (show γ '' Ici (T K hK) ⊆ Kᶜ from ?_) ⟨t, ht, rfl⟩
    rintro x ⟨s, hs, rfl⟩
    exact hT K hK s hs
  let e : SurfaceEnd X := {
    region := fun K hK => connectedComponentIn Kᶜ (γ (T K hK))
    component := fun K hK => ⟨γ (T K hK), hT K hK _ le_rfl, rfl⟩
    nested := by
      intro K L hK hL hKL
      have heK := connectedComponentIn_eq (htail K hK _ (le_max_left (T K hK) (T L hL)))
      have heL := connectedComponentIn_eq (htail L hL _ (le_max_right (T K hK) (T L hL)))
      rw [heK, heL]
      exact connectedComponentIn_mono _ (compl_subset_compl.mpr hKL) }
  have he : TendsToEndAlong γ atTop e := by
    intro K hK
    exact eventually_atTop.mpr ⟨T K hK, fun t ht => htail K hK t ht⟩
  exact ⟨e, he, fun d hd => TendsToEndAlong.unique hd he⟩

end SurfaceEnd

/-- Vanishing of the continuous Green truncation along a radial path gives
 its unique end, without an additional reparametrisation assumption. -/
theorem existsUnique_end_of_radial_truncatedGreen_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M] [NoncompactSpace M]
    {p : M} (hG : RiemannDynamics.HasGreenFunction p)
    (γ : C(Ico (0 : ℝ) 1, M))
    (hlim : Tendsto (truncatedGreenPotential p ∘ γ) radialApproach (𝓝 0)) :
    ∃! e : SurfaceEnd M, SurfaceEnd.TendsToEndAlong γ radialApproach e := by
  exact SurfaceEnd.existsUnique_end_of_escaping_radial_path γ
    (escapes_compacts_of_truncatedGreen_tendsto_zero hG γ radialApproach hlim)

end MCWDClassification
