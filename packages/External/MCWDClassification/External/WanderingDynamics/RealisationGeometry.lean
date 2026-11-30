module
public import MCWDClassification.External.WanderingDynamics.MarkedSystem
public import FunctionTheory.Topology.LocallyFiniteCompactFamily
public import FunctionTheory.Topology.DisjointCompactComplement
public import FunctionTheory.Topology.SeparatedExhaustion

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Fixed geometry for the recursive approximation. The compact exhaustion
contains earlier working neighbourhoods and avoids all later ones. -/
structure RealisationGeometry (Φ : MarkedHolomorphicSystem) where
  working : ℕ → Set ℂ
  isOpen : ∀ n, IsOpen (working n)
  contains : ∀ n, Φ.compactSet n ⊆ working n
  compact_closure : ∀ n, IsCompact (closure (working n))
  closure_subset_domain : ∀ n, closure (working n) ⊆ Φ.domain n
  disjoint_closures : Pairwise (fun i j =>
    Disjoint (closure (working i)) (closure (working j)))
  escape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ working n, R < ‖z‖
  exhaustion : ℕ → Set ℂ
  compact_exhaustion : ∀ n, IsCompact (exhaustion n)
  monotone_exhaustion : Monotone exhaustion
  contains_earlier : ∀ m n, m < n → closure (working m) ⊆ exhaustion n
  avoids_later : ∀ n j, n ≤ j → Disjoint (exhaustion n) (closure (working j))
  cofinal_interiors : ∀ P : Set ℂ, IsCompact P →
    ∃ N, ∀ n ≥ N, P ⊆ interior (exhaustion n)
  centre : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  contains_trapping_disc : ∀ n, closedBall centre radius ⊆ exhaustion n

/-- The model's disjoint compact sets escaping uniformly to infinity provide
all the fixed geometry; no exhaustion or trapping-disc hypotheses are added
to the main theorem's input. -/
theorem exists_realisation_geometry
    (Φ : MarkedHolomorphicSystem)
    (hdis : Pairwise (fun i j => Disjoint (Φ.compactSet i) (Φ.compactSet j)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Φ.compactSet n, R < ‖z‖) :
    Nonempty (RealisationGeometry Φ) := by
  obtain ⟨Z, hZo, hKZ, hZc, hZD, hZdis, hZescape⟩ :=
    FunctionTheory.exists_disjoint_escaping_open_neighborhoods
      Φ.compactSet Φ.domain Φ.isCompact hdis hescape Φ.isOpen Φ.compact_subset_domain
  obtain ⟨W, hWo, hKW, hWc, hWZ, hWdis, hWescape⟩ :=
    FunctionTheory.exists_disjoint_escaping_open_neighborhoods
      Φ.compactSet Z Φ.isCompact hdis hescape hZo hKZ
  obtain ⟨c, r, hr, hB⟩ := FunctionTheory.exists_closedBall_disjoint_locallyFinite_compacts
    (fun n => closure (Z n)) hZc
    (FunctionTheory.locallyFinite_of_uniform_norm_escape _ hZescape) hZdis
  let A := FunctionTheory.separatedExhaustion (fun n => closure (W n)) Z (closedBall c r)
  have hBZ : Disjoint (closedBall c r) (⋃ n, Z n) :=
    hB.mono_right (iUnion_mono (fun _ => subset_closure))
  have hZe : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Z n, R < ‖z‖ := by
    intro R
    filter_upwards [hZescape R] with n hn
    exact fun z hz => hn z (subset_closure hz)
  have hZpair : Pairwise (fun i j => Disjoint (Z i) (Z j)) :=
    fun i j hij => (hZdis hij).mono subset_closure subset_closure
  exact ⟨{
    working := W
    isOpen := hWo
    contains := hKW
    compact_closure := hWc
    closure_subset_domain := fun n => (hWZ n).trans (subset_closure.trans (hZD n))
    disjoint_closures := hWdis
    escape := fun R => (hWescape R).mono (fun n hn z hz => hn z (subset_closure hz))
    exhaustion := A
    compact_exhaustion := FunctionTheory.isCompact_separatedExhaustion
      _ _ _ hWc hZo (isCompact_closedBall c r)
    monotone_exhaustion := FunctionTheory.monotone_separatedExhaustion _ _ _
    contains_earlier := fun m n hmn =>
      FunctionTheory.earlier_subset_separatedExhaustion _ _ _ hWZ hZpair hmn
    avoids_later := fun n j hnj =>
      FunctionTheory.disjoint_separatedExhaustion_later _ _ _ hWZ hnj
    cofinal_interiors := fun P hP =>
      FunctionTheory.compact_eventually_subset_interior_separatedExhaustion _ _ _ hZe hP
    centre := c
    radius := r
    radius_pos := hr
    contains_trapping_disc := FunctionTheory.subset_separatedExhaustion_of_disjoint _ _ _ hBZ
  }⟩

end WanderingDynamics
