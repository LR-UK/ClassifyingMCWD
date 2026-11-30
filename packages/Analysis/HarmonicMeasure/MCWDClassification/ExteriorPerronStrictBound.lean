module
public import MCWDClassification.PositiveHarmonicPerronBound

@[expose] public section
open Set Metric Topology Filter
open scoped Manifold ContDiff
namespace MCWDClassification
open RiemannDynamics
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The existing strong maximum principle on a connected open region.
The clopen argument is reused from RiemannDynamics BipolarGreen/Pieces,
Copyright (c) 2026 Will (Ziang) Li, Apache 2.0. -/
theorem surface_subharmonic_eq_of_max_on : ∀ (Ω : Set M) (w : M → ℝ) (xm : M),
    IsOpen Ω → IsPreconnected Ω →
    xm ∈ Ω → MSubharmonicOn w Ω → (∀ x ∈ Ω, w x ≤ w xm) → ∀ x ∈ Ω, w x = w
        xm := by
  intro Ω w xm hΩo hΩc hxm hwsub hmax
  have hso : IsOpen {x | x ∈ Ω ∧ w x = w xm} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxΩ, hxw⟩
    have hmax' : ∀ y ∈ Ω, w y ≤ w x := fun y hy ↦ (hmax y hy).trans_eq hxw.symm
    have hev := MSubharmonicAt.eventually_eq_of_le hΩo hxΩ hwsub hmax'
    filter_upwards [hev, hΩo.mem_nhds hxΩ] with y hy hyΩ
    exact ⟨hyΩ, hy.trans hxw⟩
  have hto : IsOpen {x | x ∈ Ω ∧ w x ≠ w xm} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxΩ, hxw⟩
    have hcont : ContinuousAt w x := (hwsub x hxΩ).continuousAt
    filter_upwards [hcont.eventually_ne hxw, hΩo.mem_nhds hxΩ] with y hy hyΩ
    exact ⟨hyΩ, hy⟩
  have hsub : Ω ⊆ {x | x ∈ Ω ∧ w x = w xm} ∪ {x | x ∈ Ω ∧ w x ≠ w xm} := by
    intro x hx
    by_cases hxw : w x = w xm
    · exact Or.inl ⟨hx, hxw⟩
    · exact Or.inr ⟨hx, hxw⟩
  have hdisj : Disjoint {x | x ∈ Ω ∧ w x = w xm} {x | x ∈ Ω ∧ w x ≠ w xm} := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨-, h1⟩, -, h2⟩
    exact h2 h1
  have hres := hΩc.subset_left_of_subset_union hso hto hdisj hsub ⟨xm, hxm, hxm, rfl⟩
  exact fun x hx ↦ (hres hx).2

/-- A strict upper bound at one point propagates through a connected open region. -/
theorem surface_subharmonic_lt_of_le_of_exists_lt
    (W : Set M) (hw : IsOpen W) (hc : IsPreconnected W)
    (v : M → ℝ) (hv : MSubharmonicOn v W) (c : ℝ)
    (hle : ∀ x ∈ W, v x ≤ c) (hlt : ∃ y ∈ W, v y < c) :
    ∀ x ∈ W, v x < c := by
  intro x hx
  rcases lt_or_eq_of_le (hle x hx) with h | h
  · exact h
  · obtain ⟨y, hy, hylt⟩ := hlt
    have heq := surface_subharmonic_eq_of_max_on W v x hw hc hx hv
      (fun z hz => (hle z hz).trans_eq h.symm) y hy
    exact False.elim ((ne_of_lt hylt) (heq.trans h))

/-- The exterior envelope of every coordinate disk is strictly below one
throughout its exterior when the surface carries a positive nonconstant
harmonic function. -/
theorem coordDisk_perronEnvelope_lt_one
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M]
    (u : M → ℝ) (hu : MHarmonicOn u univ)
    (hpos : ∀ x, 0 < u x) (hn : ∃ x y, u x ≠ u y)
    (D : CoordDisk M) :
    ∀ x ∈ D.closedCarrierᶜ,
      compactSupportPerronEnvelope D.closedCarrierᶜ x < 1 := by
  have hne : D.closedCarrier.Nonempty := by
    refine ⟨D.center, ?_⟩
    exact ⟨chartAt ℂ D.center D.center, mem_closedBall_self D.radius_pos.le,
      (chartAt ℂ D.center).left_inv (mem_chart_source ℂ D.center)⟩
  have hopen := D.isCompact_closedCarrier.isClosed.isOpen_compl
  obtain ⟨hH, hb⟩ := compactSupportPerronEnvelope_harmonic D.closedCarrierᶜ hopen
  exact surface_subharmonic_lt_of_le_of_exists_lt D.closedCarrierᶜ hopen
    (isConnected_coordDisk_compl D).isPreconnected _
    (fun x hx => (hH x hx).msubharmonicAt) 1 (fun x hx => (hb x hx).2)
    (exists_compactSupportPerronEnvelope_lt_one («ω» := ω) u hu hpos hn
      D.closedCarrier D.isCompact_closedCarrier hne)

/-- On any nonempty compact subset of the exterior, the envelope is bounded
by a single constant strictly below one. This is the bound needed on the
outer circle in the Green-family estimate. -/
theorem coordDisk_perronEnvelope_compact_bound
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M]
    (u : M → ℝ) (hu : MHarmonicOn u univ)
    (hpos : ∀ x, 0 < u x) (hn : ∃ x y, u x ≠ u y)
    (D : CoordDisk M) (K : Set M) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ D.closedCarrierᶜ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ x ∈ K, compactSupportPerronEnvelope D.closedCarrierᶜ x ≤ q := by
  obtain ⟨hH, hb⟩ := compactSupportPerronEnvelope_harmonic D.closedCarrierᶜ
    D.isCompact_closedCarrier.isClosed.isOpen_compl
  have hc : ContinuousOn (compactSupportPerronEnvelope D.closedCarrierᶜ) K :=
    fun x hx => (hH x (hsub hx)).msubharmonicAt.continuousAt.continuousWithinAt
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne hc
  exact ⟨_, (hb a (hsub ha)).1,
    coordDisk_perronEnvelope_lt_one u hu hpos hn D a (hsub ha), hmax⟩

end MCWDClassification
