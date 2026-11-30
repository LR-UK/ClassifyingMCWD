module
public import MCWDClassification.Prop52MinimizingDeckReturns
public import MCWDClassification.Prop52PowerLimitWitnesses
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.DeckTorsionFree

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The actual origin-displacement minimisers have powers converging to
nonidentity elements of the SAME retained geometric limit, in arbitrarily
small neighbourhoods of identity. Both the minimizing generators and the
power witnesses are retained for coordinate comparison. -/
theorem prop52_minimizing_deck_power_limits
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut)) :
    ∃ γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)),
      (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
      (∀ n (δ : discDeckGroup (P.cover (n + A.cutoff))), δ ≠ 1 →
        ‖((γ n).val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖) ∧
      ∀ U : Set DiscAut, U ∈ 𝓝 (1 : DiscAut) →
        ∃ (η : H) (m k : ℕ → ℕ), η ≠ 1 ∧ η.val ∈ U ∧ StrictMono k ∧
          Tendsto (fun n => (γ (k n)).val ^ m (k n)) atTop (𝓝 η.val) := by
  obtain ⟨γ, hne, ht, hmin⟩ := A.prop52_exists_minimizing_small_deck_returns
  refine ⟨γ, hne, ht, hmin, ?_⟩
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  intro U hU
  obtain ⟨η, m, k, hηH, hηU, hηne, hk, hpow⟩ :=
    prop52_geometric_limit_power_witnesses_in_nhds J (H : Set DiscAut) hlim
      (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
      (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff))) γ hne ht hU
  exact ⟨⟨η, hηH⟩, m, k, fun h => hηne (congrArg Subtype.val h), hηU, hk, hpow⟩

end AnnularCoordinateData

/-- The actual thin noncontracting system supplies the retained harmonic
coordinate, its geometric limit, and minimizing generators with the power
limits used for boundary-parameter comparison. No limit of varying strip
coordinates is an input. -/
theorem prop52_exists_actual_minimizing_power_limit_setup
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (u : ∀ n, C(F.U n, ℝ))
      (A : AnnularCoordinateData P G H c),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      ∃ γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)),
        (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
        (∀ n (δ : discDeckGroup (P.cover (n + A.cutoff))), δ ≠ 1 →
          ‖((γ n).val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖) ∧
        ∀ U : Set DiscAut, U ∈ 𝓝 (1 : DiscAut) →
          ∃ (η : H) (m k : ℕ → ℕ), η ≠ 1 ∧ η.val ∈ U ∧ StrictMono k ∧
            Tendsto (fun n => (γ (k n)).val ^ m (k n)) atTop (𝓝 η.val) := by
  obtain ⟨G, H, c, u, D, hmodel, hc, hu, hcanonical, hh, ho, hrec,
      hnon, hdist, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  obtain ⟨A⟩ := hmodel
  exact ⟨G, H, c, u, A, hc, hu, hrec, hcanonical.2.1,
    A.prop52_minimizing_deck_power_limits hcanonical.2.1⟩

end MCWDClassification.PreferredDiscLift
