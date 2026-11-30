module
public import MCWDClassification.SurfaceCompactMaximum

@[expose] public section
open Set Filter Topology InnerProductSpace
open RiemannDynamics
noncomputable section
namespace MCWDClassification

/-- Zero extension is continuous at an exterior point when the interior
limit is zero; no boundary values of the original total function are used. -/
theorem continuousAt_zero_extension_of_boundary_limit
    (Ω : Set ℂ) [DecidablePred (· ∈ Ω)] (w : ℂ → ℝ) (x : ℂ) (hx : x ∉ Ω)
    (hlim : Tendsto w (𝓝[Ω] x) (𝓝 0)) :
    ContinuousAt (fun z => if z ∈ Ω then w z else 0) x := by
  classical
  let W : ℂ → ℝ := fun z => if z ∈ Ω then w z else 0
  have hinside : Tendsto W (𝓝[Ω] x) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [W, hz]
  have houtside : Tendsto W (𝓝[Ωᶜ] x) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ∉ Ω at hz
    simp [W, hz]
  change Tendsto W (𝓝 x) (𝓝 (W x))
  have hxW : W x = 0 := by simp [W, hx]
  rw [hxW, nhds_eq_nhdsWithin_sup_nhdsWithin x (union_compl_self Ω).symm]
  exact hinside.sup houtside

/-- The uniformisation maximum principle with boundary values supplied
as limits from within a relatively compact plane domain. -/
theorem harmonic_le_zero_of_zero_boundary_limits
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hproper : Ω ≠ univ)
    (hc : IsCompact (closure Ω)) (w : ℂ → ℝ)
    (hw : MHarmonicOn w Ω)
    (hlim : ∀ x ∈ closure Ω \ Ω, Tendsto w (𝓝[Ω] x) (𝓝 0)) :
    ∀ x ∈ Ω, w x ≤ 0 := by
  classical
  let W : ℂ → ℝ := fun z => if z ∈ Ω then w z else 0
  have hWharm : MHarmonicOn W Ω := by
    intro x hx
    have heq : w =ᶠ[𝓝 x] W := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      simp [W, hz]
    have hh := hw x hx
    change HarmonicAt w x at hh
    change HarmonicAt W x
    exact (harmonicAt_congr_nhds heq).mp hh
  have hWsub : MSubharmonicOn W Ω := fun x hx => (hWharm x hx).msubharmonicAt
  have hfront : ∀ x ∈ closure Ω \ Ω, ContinuousAt W x ∧ W x ≤ 0 := by
    intro x hx
    refine ⟨continuousAt_zero_extension_of_boundary_limit Ω w x hx.2 (hlim x hx), ?_⟩
    simp [W, hx.2]
  have hmax := surface_subharmonic_compact_maximum Ω W 0 (closure Ω)
    hΩ hproper hWsub hc
    (fun x hx hout => False.elim (hout (subset_closure hx))) hfront
  intro x hx
  simpa [W, hx] using hmax x hx

/-- A harmonic function with zero boundary limits on a relatively compact
plane domain vanishes throughout that domain. -/
theorem harmonic_eq_zero_of_zero_boundary_limits
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hproper : Ω ≠ univ)
    (hc : IsCompact (closure Ω)) (w : ℂ → ℝ)
    (hw : MHarmonicOn w Ω)
    (hlim : ∀ x ∈ closure Ω \ Ω, Tendsto w (𝓝[Ω] x) (𝓝 0)) :
    ∀ x ∈ Ω, w x = 0 := by
  have hle := harmonic_le_zero_of_zero_boundary_limits Ω hΩ hproper hc w hw hlim
  have hneg : MHarmonicOn (fun z => -w z) Ω := fun x hx => (hw x hx).neg
  have hnlim : ∀ x ∈ closure Ω \ Ω,
      Tendsto (fun z => -w z) (𝓝[Ω] x) (𝓝 0) := by
    intro x hx
    simpa only [neg_zero] using (hlim x hx).neg
  have hge := harmonic_le_zero_of_zero_boundary_limits Ω hΩ hproper hc _ hneg hnlim
  intro x hx
  exact le_antisymm (hle x hx) (neg_nonpos.mp (hge x hx))


/-- Boundary limits determine a harmonic function on a positive-radius
round annulus, without prescribing arbitrary values outside the annulus. -/
theorem harmonic_eq_zero_on_round_annulus
    (r : ℝ) (hr : 0 < r) (w : ℂ → ℝ)
    (hw : MHarmonicOn w {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (hlim : ∀ x : ℂ, ‖x‖ = r ∨ ‖x‖ = 1 →
      Tendsto w (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] x) (𝓝 0)) :
    ∀ x : ℂ, r < ‖x‖ ∧ ‖x‖ < 1 → w x = 0 := by
  let Ω : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}
  have hopen : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hproper : Ω ≠ univ := by
    intro h
    have hz : (0 : ℂ) ∈ Ω := h.symm ▸ mem_univ 0
    change r < ‖(0 : ℂ)‖ ∧ ‖(0 : ℂ)‖ < 1 at hz
    simpa using (not_lt_of_ge hr.le) (by simpa using hz.1)
  have hcl : closure Ω ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    apply closure_minimal
    · exact fun z hz => ⟨hz.1.le, hz.2.le⟩
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  have hc : IsCompact (closure Ω) := by
    apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hcl hz).2
  apply harmonic_eq_zero_of_zero_boundary_limits Ω hopen hproper hc w hw
  intro x hx
  apply hlim x
  have hb := hcl hx.1
  by_cases heq : ‖x‖ = r
  · exact Or.inl heq
  · right
    have hlow : r < ‖x‖ := lt_of_le_of_ne hb.1 (Ne.symm heq)
    have hupp : ¬ ‖x‖ < 1 := fun h => hx.2 ⟨hlow, h⟩
    exact le_antisymm hb.2 (le_of_not_gt hupp)

/-- Two harmonic annular functions with the same boundary limits agree. -/
theorem harmonic_eq_on_round_annulus_of_difference_limits
    (r : ℝ) (hr : 0 < r) (u v : ℂ → ℝ)
    (hu : MHarmonicOn u {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (hv : MHarmonicOn v {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (hlim : ∀ x : ℂ, ‖x‖ = r ∨ ‖x‖ = 1 →
      Tendsto (fun z => u z - v z)
        (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] x) (𝓝 0)) :
    EqOn u v {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have hw : MHarmonicOn (fun z => u z - v z)
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    intro x hx
    simpa only [Pi.add_def, Pi.neg_def, sub_eq_add_neg] using (hu x hx).add (hv x hx).neg
  intro x hx
  exact sub_eq_zero.mp (harmonic_eq_zero_on_round_annulus r hr _ hw hlim x hx)

end MCWDClassification
