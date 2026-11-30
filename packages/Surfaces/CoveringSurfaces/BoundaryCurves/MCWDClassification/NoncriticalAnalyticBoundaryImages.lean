module
public import MCWDClassification.CompactAnalyticArcOverlay

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- A retained conformal inverse branch carries an actual source analytic
arc to an actual analytic arc. The image set includes the SAME retained
branch source, rather than an abstract replacement curve. -/
theorem hasRegularAnalyticArcAt_image_conformal_chart
    {S : Set ℂ} {p : ℂ} (q : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ q.source) (hq : AnalyticOnNhd ℂ q q.source)
    (hqi : AnalyticOnNhd ℂ q.symm q.target)
    (hS : FunctionTheory.HasRegularAnalyticArcAt S p) :
    FunctionTheory.HasRegularAnalyticArcAt (q '' (S ∩ q.source)) (q p) := by
  have hpre : FunctionTheory.HasRegularAnalyticArcAt (q.symm ⁻¹' S) (q p) := by
    apply hasRegularAnalyticArcAt_preimage_conformal_chart (q.map_source hp) hqi hq
    simpa only [q.left_inv hp] using hS
  apply hasRegularAnalyticArcAt_congr_nhds hpre
  filter_upwards [q.open_target.mem_nhds (q.map_source hp)] with y hy
  constructor
  · intro hyS
    exact ⟨q.symm y, ⟨hyS, q.map_target hy⟩, q.right_inv hy⟩
  · rintro ⟨z, ⟨hzS, hzq⟩, hzy⟩
    change q.symm y ∈ S
    simpa only [← hzy, q.left_inv hzq] using hzS

/-- The regularity of each named source-frontier branch gives the local
intersection/coincidence alternative for its actual mapped branch, using
the same analytic inverse maps already selected for sheet counts. -/
theorem retained_boundary_images_coincide_or_intersection_isolated
    {f : ℂ → ℂ} {C : Set ℂ} {p r y : ℂ}
    (q s : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ q.source) (hr : r ∈ s.source)
    (hqf : (q : ℂ → ℂ) = f) (hsf : (s : ℂ → ℂ) = f)
    (hqa : AnalyticOnNhd ℂ q q.source) (hqi : AnalyticOnNhd ℂ q.symm q.target)
    (hsa : AnalyticOnNhd ℂ s s.source) (hsi : AnalyticOnNhd ℂ s.symm s.target)
    (hpy : f p = y) (hry : f r = y)
    (hpreg : FunctionTheory.HasRegularAnalyticArcAt (frontier C) p)
    (hrreg : FunctionTheory.HasRegularAnalyticArcAt (frontier C) r) :
    (∀ᶠ z in 𝓝 y,
      z ∈ f '' (frontier C ∩ q.source) ↔ z ∈ f '' (frontier C ∩ s.source)) ∨
    (∀ᶠ z in 𝓝 y,
      z ∈ (f '' (frontier C ∩ q.source)) ∩ (f '' (frontier C ∩ s.source)) → z = y) := by
  have hQ := hasRegularAnalyticArcAt_image_conformal_chart q hp hqa hqi hpreg
  have hS := hasRegularAnalyticArcAt_image_conformal_chart s hr hsa hsi hrreg
  rw [hqf, hpy] at hQ
  rw [hsf, hry] at hS
  exact regular_analytic_arcs_coincide_or_intersection_isolated hQ hS

/-- At a regular target value, the SAME finite named noncritical source
branches have a derived common neighbourhood with exact pairwise
coincidence or singleton intersection. This supplies a local finite
overlay directly from the analytic boundary data. -/
theorem retained_finite_boundary_images_common_neighbourhood
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {C : Set ℂ}
    (p : ι → ℂ) (y : ℂ) (q : ι → OpenPartialHomeomorph ℂ ℂ)
    (hp : ∀ i, p i ∈ (q i).source)
    (hqf : ∀ i, (q i : ℂ → ℂ) = f)
    (hqa : ∀ i, AnalyticOnNhd ℂ (q i) (q i).source)
    (hqi : ∀ i, AnalyticOnNhd ℂ (q i).symm (q i).target)
    (hpy : ∀ i, f (p i) = y)
    (hpreg : ∀ i, FunctionTheory.HasRegularAnalyticArcAt (frontier C) (p i)) :
    ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧
      ∀ i j,
        (∀ z ∈ U, z ∈ f '' (frontier C ∩ (q i).source) ↔
          z ∈ f '' (frontier C ∩ (q j).source)) ∨
        (∀ z ∈ U, z ∈ (f '' (frontier C ∩ (q i).source)) ∩
          (f '' (frontier C ∩ (q j).source)) → z = y) := by
  apply finite_regular_analytic_germs_common_neighbourhood
  intro i
  have hi := hasRegularAnalyticArcAt_image_conformal_chart (q i) (hp i) (hqa i) (hqi i) (hpreg i)
  simpa only [hqf i, hpy i] using hi

/-- The same actual finite family has a common regular edge germ at every
nearby NONCENTRAL point where two named mapped branches meet. Neither
intersection isolation nor common-edge existence is a hypothesis. -/
theorem retained_finite_boundary_images_incident_coincidence
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {C : Set ℂ}
    (p : ι → ℂ) (y : ℂ) (q : ι → OpenPartialHomeomorph ℂ ℂ)
    (hp : ∀ i, p i ∈ (q i).source)
    (hqf : ∀ i, (q i : ℂ → ℂ) = f)
    (hqa : ∀ i, AnalyticOnNhd ℂ (q i) (q i).source)
    (hqi : ∀ i, AnalyticOnNhd ℂ (q i).symm (q i).target)
    (hpy : ∀ i, f (p i) = y)
    (hpreg : ∀ i, FunctionTheory.HasRegularAnalyticArcAt (frontier C) (p i)) :
    ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, z ≠ y → ∀ i j,
        z ∈ f '' (frontier C ∩ (q i).source) →
        z ∈ f '' (frontier C ∩ (q j).source) →
        ∀ᶠ w in 𝓝 z, w ∈ f '' (frontier C ∩ (q i).source) ↔
          w ∈ f '' (frontier C ∩ (q j).source) := by
  apply finite_regular_analytic_germs_incident_coincidence
  intro i
  have hi := hasRegularAnalyticArcAt_image_conformal_chart (q i) (hp i) (hqa i) (hqi i) (hpreg i)
  simpa only [hqf i, hpy i] using hi

/-- Finite compact actual boundary fragments in retained noncritical
inverse charts have a derived finite TARGET overlay exception set. Both
mapped-curve regularity and intersection/coincidence are proved, not
supplied. The target curves remain images of the actual source frontier
in the SAME retained chart sources. -/
theorem finite_compact_conformal_boundary_fragments_overlay
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {C : Set ℂ}
    (K : ι → Set ℂ) (q : ι → OpenPartialHomeomorph ℂ ℂ)
    (hK : ∀ i, IsCompact (K i)) (hKC : ∀ i, K i ⊆ frontier C)
    (hKq : ∀ i, K i ⊆ (q i).source)
    (hqf : ∀ i, (q i : ℂ → ℂ) = f)
    (hqa : ∀ i, AnalyticOnNhd ℂ (q i) (q i).source)
    (hqi : ∀ i, AnalyticOnNhd ℂ (q i).symm (q i).target)
    (hreg : ∀ i, ∀ p ∈ K i, FunctionTheory.HasRegularAnalyticArcAt (frontier C) p) :
    ∃ E : Set ℂ, E.Finite ∧ E ⊆ ⋃ i, f '' K i ∧
      ∀ i j y, y ∈ (f '' K i) ∩ (f '' K j) → y ∉ E →
        ∀ᶠ z in 𝓝 y, z ∈ f '' (frontier C ∩ (q i).source) ↔
          z ∈ f '' (frontier C ∩ (q j).source) := by
  have hcompact : ∀ i, IsCompact (f '' K i) := by
    intro i
    rw [← hqf i]
    exact (hK i).image_of_continuousOn ((q i).continuousOn.mono (hKq i))
  apply finite_compact_analytic_fragments_overlay (fun i => f '' K i)
    (fun i => f '' (frontier C ∩ (q i).source)) hcompact
  · intro i
    exact image_mono (fun p hp => ⟨hKC i hp, hKq i hp⟩)
  · intro i y hy
    obtain ⟨p, hpK, rfl⟩ := hy
    have hh := hasRegularAnalyticArcAt_image_conformal_chart (q i) (hKq i hpK)
      (hqa i) (hqi i) (hreg i p hpK)
    simpa only [hqf i] using hh
end MCWDClassification

