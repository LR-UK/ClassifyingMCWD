module
public import MCWDClassification.EndCurveLimits

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.SurfaceEnd
variable {X : Type*} [TopologicalSpace X]

/-- Equality of the selected components determines equality of ends. -/
theorem ext_regions {e d : SurfaceEnd X}
    (h : ∀ K hK, e.region K hK = d.region K hK) : e = d := by
  cases e
  cases d
  congr 1
  funext K hK
  exact h K hK

/-- A curve cannot approach two different component-based ends. -/
theorem TendsToEnd.unique {γ : ℝ → X} {e d : SurfaceEnd X}
    (he : TendsToEnd γ e) (hd : TendsToEnd γ d) : e = d := by
  apply ext_regions
  intro K hK
  obtain ⟨t, ht, ht'⟩ := ((he K hK).and (hd K hK)).exists
  rw [e.region_eq_component K hK ht, d.region_eq_component K hK ht']

/-- Approach to an end forces the curve to leave every compact set. -/
theorem TendsToEnd.escapes {γ : ℝ → X} {e : SurfaceEnd X} (he : TendsToEnd γ e) :
    ∀ K, IsCompact K → ∀ᶠ t in atTop, γ t ∉ K := by
  intro K hK
  filter_upwards [he K hK] with t ht
  exact e.region_subset_compl K hK ht

/-- A continuous curve leaving every compact set determines a unique end.
Its connected tails select the compatible components from the manuscript's
definition; no end-compactification neighbourhood description is used. -/
theorem existsUnique_end_of_escaping_curve (γ : C(ℝ, X))
    (hesc : ∀ K, IsCompact K → ∀ᶠ t in atTop, γ t ∉ K) :
    ∃! e : SurfaceEnd X, TendsToEnd γ e := by
  let T : (K : Set X) → IsCompact K → ℝ :=
    fun K hK => (eventually_atTop.mp (hesc K hK)).choose
  have hT (K : Set X) (hK : IsCompact K) : ∀ t ≥ T K hK, γ t ∉ K :=
    (eventually_atTop.mp (hesc K hK)).choose_spec
  have htail (K : Set X) (hK : IsCompact K) (t : ℝ) (ht : T K hK ≤ t) :
      γ t ∈ connectedComponentIn Kᶜ (γ (T K hK)) := by
    apply (isPreconnected_Ici.image γ γ.continuous.continuousOn).subset_connectedComponentIn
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
  have he : TendsToEnd γ e := by
    intro K hK
    exact eventually_atTop.mpr ⟨T K hK, fun t ht => htail K hK t ht⟩
  exact ⟨e, he, fun d hd => hd.unique he⟩

end MCWDClassification.SurfaceEnd
