module
public import MCWDClassification.AnnulusBoundaryCollars

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- If every interior band eventually separates a bounded real-valued
function onto one side, the function converges to an endpoint. -/
theorem tendsto_endpoint_of_eventual_band_sides {α : Type*}
    (F : Filter α) (f : α → ℝ) (s t : ℝ) (hst : s < t)
    (hbound : ∀ᶠ x in F, s < f x ∧ f x < t)
    (hsides : ∀ a b : ℝ, s < a → a ≤ b → b < t →
      (∀ᶠ x in F, f x < a) ∨ (∀ᶠ x in F, b < f x)) :
    Tendsto f F (𝓝 s) ∨ Tendsto f F (𝓝 t) := by
  let m := (s + t) / 2
  have hsm : s < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  rcases hsides m m hsm le_rfl hmt with hlo | hhi
  · left
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hbound] with x hx
      exact ha.trans hx.1
    · intro b hb
      rcases hsides (min b m) m (lt_min hb hsm) (min_le_right _ _) hmt with h | h
      · filter_upwards [h] with x hx
        exact hx.trans_le (min_le_left _ _)
      · filter_upwards [hlo, h] with x hx hx'
        exact False.elim ((not_lt_of_ge hx.le) hx')
  · right
    apply tendsto_order.mpr
    constructor
    · intro a ha
      rcases hsides m (max a m) hsm (le_max_right _ _) (max_lt ha hmt) with h | h
      · filter_upwards [hhi, h] with x hx hx'
        exact False.elim ((not_lt_of_ge hx.le) hx')
      · filter_upwards [h] with x hx
        exact (le_max_left _ _).trans_lt hx
    · intro b hb
      filter_upwards [hbound] with x hx
      exact hx.2.trans hb

/-- Along any approach to either source boundary of a round-annulus
coordinate, the image norm converges to a target boundary radius. -/
theorem annulus_coordinate_norm_tendsto_endpoint {α : Type*}
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (F : Filter α) (z : α → ℂ) (hz : ∀ᶠ x in F, z x ∈ e.source)
    (hnorm : Tendsto (fun x => ‖z x‖) F (𝓝 r) ∨
      Tendsto (fun x => ‖z x‖) F (𝓝 1)) :
    Tendsto (fun x => ‖e (z x)‖) F (𝓝 s) ∨
      Tendsto (fun x => ‖e (z x)‖) F (𝓝 1) := by
  apply tendsto_endpoint_of_eventual_band_sides F _ s 1 hs1
  · filter_upwards [hz] with x hx
    have h := e.map_source hx
    rw [ht] at h
    exact h
  · intro a b ha hab hb
    obtain ⟨c, d, hrc, hc1, hrd, hd1, hinner, houter⟩ :=
      annulus_coordinate_boundary_collar_sides e r s a b hr hr1 hs ht ha hab hb
    rcases hnorm with hn | hn
    · have hnear := (tendsto_order.mp hn).2 c hrc
      rcases hinner with h | h
      · left
        filter_upwards [hz, hnear] with x hx hx'
        rw [hs] at hx
        exact h (z x) ⟨hx.1, hx'⟩
      · right
        filter_upwards [hz, hnear] with x hx hx'
        rw [hs] at hx
        exact h (z x) ⟨hx.1, hx'⟩
    · have hnear := (tendsto_order.mp hn).1 d hd1
      rcases houter with h | h
      · left
        filter_upwards [hz, hnear] with x hx hx'
        rw [hs] at hx
        exact h (z x) ⟨hx', hx.2⟩
      · right
        filter_upwards [hz, hnear] with x hx hx'
        rw [hs] at hx
        exact h (z x) ⟨hx', hx.2⟩

/-- The boundary-radius conclusion applies at every point of either source
circle, with limits taken from within the coordinate domain. -/
theorem annulus_coordinate_norm_boundary_limit
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (x : ℂ) (hx : ‖x‖ = r ∨ ‖x‖ = 1) :
    Tendsto (fun z => ‖e z‖) (𝓝[e.source] x) (𝓝 s) ∨
      Tendsto (fun z => ‖e z‖) (𝓝[e.source] x) (𝓝 1) := by
  apply annulus_coordinate_norm_tendsto_endpoint e r s hr hr1 hs1 hs ht
    (𝓝[e.source] x) id self_mem_nhdsWithin
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[e.source] x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases hx with hx | hx
  · exact Or.inl (hx ▸ hn)
  · exact Or.inr (hx ▸ hn)


/-- Approaches from the source whose norms tend to a specified radius,
without choosing a point on the boundary circle. -/
def annulusRadialApproach (e : OpenPartialHomeomorph ℂ ℂ) (q : ℝ) : Filter ℂ :=
  Filter.comap (fun z : ℂ => ‖z‖) (𝓝 q) ⊓ 𝓟 e.source

/-- A single target radius is selected for an entire source boundary end. -/
theorem annulus_coordinate_uniform_boundary_radius
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (q : ℝ) (hq : q = r ∨ q = 1) :
    ∃ t : ℝ, (t = s ∨ t = 1) ∧
      Tendsto (fun z => ‖e z‖) (annulusRadialApproach e q) (𝓝 t) := by
  have hz : ∀ᶠ z in annulusRadialApproach e q, z ∈ e.source :=
    le_principal_iff.mp inf_le_right
  have hn : Tendsto (fun z : ℂ => ‖z‖) (annulusRadialApproach e q) (𝓝 q) :=
    tendsto_comap.mono_left inf_le_left
  have hn' : Tendsto (fun z : ℂ => ‖z‖) (annulusRadialApproach e q) (𝓝 r) ∨
      Tendsto (fun z : ℂ => ‖z‖) (annulusRadialApproach e q) (𝓝 1) := by
    rcases hq with hq | hq
    · exact Or.inl (hq ▸ hn)
    · exact Or.inr (hq ▸ hn)
  rcases annulus_coordinate_norm_tendsto_endpoint e r s hr hr1 hs1 hs ht
      (annulusRadialApproach e q) id hz hn' with h | h
  · exact ⟨s, Or.inl rfl, h⟩
  · exact ⟨1, Or.inr rfl, h⟩

/-- The same target radius works at every point of a given source boundary circle. -/
theorem annulus_coordinate_same_radius_on_boundary_circle
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (q : ℝ) (hq : q = r ∨ q = 1) :
    ∃ t : ℝ, (t = s ∨ t = 1) ∧ ∀ x : ℂ, ‖x‖ = q →
      Tendsto (fun z => ‖e z‖) (𝓝[e.source] x) (𝓝 t) := by
  obtain ⟨t, ht', hlim⟩ :=
    annulus_coordinate_uniform_boundary_radius e r s hr hr1 hs1 hs ht q hq
  refine ⟨t, ht', ?_⟩
  intro x hx
  apply hlim.mono_left
  change 𝓝[e.source] x ≤ Filter.comap (fun z : ℂ => ‖z‖) (𝓝 q) ⊓ 𝓟 e.source
  refine le_inf ?_ inf_le_right
  apply tendsto_iff_comap.mp
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[e.source] x) (𝓝 ‖x‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hx ▸ hn

end MCWDClassification
