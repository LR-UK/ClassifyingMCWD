module
public import FunctionTheory.Analytic.OpenHolomorphic
public import FunctionTheory.Conformal.CriticalNeighborhoodChain

@[expose] public section

/-!
# Marked holomorphic non-autonomous systems

This records the manuscript's compact-set models using functions on their
actual open domains. Openness is the author's accepted local-nonconstancy
condition. The inclusion of each finite marked set in its compact set is
explicit, as required by review M4. No realization result is assumed here.
-/

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Compact models with open holomorphic maps and forward-invariant finite
markings containing every critical point in the compact sets. -/
structure MarkedHolomorphicSystem where
  compactSet : ℕ → Set ℂ
  domain : ℕ → Set ℂ
  marks : ℕ → Set ℂ
  isCompact : ∀ n, IsCompact (compactSet n)
  isOpen : ∀ n, IsOpen (domain n)
  compact_subset_domain : ∀ n, compactSet n ⊆ domain n
  map : ∀ n, domain n → ℂ
  holomorphic : ∀ n, FunctionTheory.IsHolomorphicFunctionOn (domain n) (map n)
  openMap : ∀ n, IsOpenMap (map n)
  maps_compact : ∀ n z (hz : z ∈ compactSet n),
    map n ⟨z, compact_subset_domain n hz⟩ ∈ compactSet (n + 1)
  finite_marks : ∀ n, (marks n).Finite
  marks_subset_compact : ∀ n, marks n ⊆ compactSet n
  critical_marked : ∀ n, ∀ z ∈ compactSet n,
    deriv (FunctionTheory.domainExtension (map n)) z = 0 → z ∈ marks n
  maps_marks : ∀ n z (hz : z ∈ marks n),
    map n ⟨z, compact_subset_domain n (marks_subset_compact n hz)⟩ ∈
      marks (n + 1)

namespace MarkedHolomorphicSystem

/-- An internal representative for applying ambient-domain calculus.
Values outside the model domain are not part of the system's input. -/
noncomputable def eval (Φ : MarkedHolomorphicSystem) (n : ℕ) : ℂ → ℂ :=
  FunctionTheory.domainExtension (Φ.map n)

theorem eval_apply (Φ : MarkedHolomorphicSystem) (n : ℕ) (z : ℂ)
    (hz : z ∈ Φ.domain n) : Φ.eval n z = Φ.map n ⟨z, hz⟩ :=
  FunctionTheory.domainExtension_apply (Φ.map n) z hz

theorem analytic_eval (Φ : MarkedHolomorphicSystem) (n : ℕ) :
    AnalyticOnNhd ℂ (Φ.eval n) (Φ.domain n) :=
  ((Φ.holomorphic n).differentiableOn_extension (Φ.isOpen n)).analyticOnNhd (Φ.isOpen n)

theorem locally_nonconstant_eval (Φ : MarkedHolomorphicSystem) (n : ℕ) :
    ∀ a ∈ Φ.domain n, ¬ ∀ᶠ z in 𝓝 a, Φ.eval n z = Φ.eval n a := by
  intro a ha
  have H := ((Φ.holomorphic n).isOpenMap_iff_locally_nonconstant (Φ.isOpen n)).mp
    (Φ.openMap n) ⟨a, ha⟩
  simpa only [eval, FunctionTheory.domainExtension_apply (Φ.map n) a ha] using H

theorem mapsTo_eval_compact (Φ : MarkedHolomorphicSystem) (n : ℕ) :
    MapsTo (Φ.eval n) (Φ.compactSet n) (Φ.compactSet (n + 1)) := by
  intro z hz
  rw [Φ.eval_apply n z (Φ.compact_subset_domain n hz)]
  exact Φ.maps_compact n z hz

theorem mapsTo_eval_marks (Φ : MarkedHolomorphicSystem) (n : ℕ) :
    MapsTo (Φ.eval n) (Φ.marks n) (Φ.marks (n + 1)) := by
  intro z hz
  rw [Φ.eval_apply n z (Φ.compact_subset_domain n (Φ.marks_subset_compact n hz))]
  exact Φ.maps_marks n z hz

/-- Compact model data provide all neighbourhood and boundary-critical-point
hypotheses needed for the finite-chain correction. -/
theorem exists_working_neighborhoods (Φ : MarkedHolomorphicSystem) (N : ℕ) :
    ∃ V : ℕ → Set ℂ,
      (∀ n ≤ N, IsOpen (V n) ∧ Φ.compactSet n ⊆ V n ∧
        closure (V n) ⊆ Φ.domain n ∧ IsCompact (closure (V n)) ∧
        ∀ z ∈ closure (V n), deriv (Φ.eval n) z = 0 → z ∈ Φ.marks n) ∧
      ∀ n < N, MapsTo (Φ.eval n) (closure (V n)) (V (n + 1)) :=
  FunctionTheory.exists_finite_critical_neighborhood_chain N
    Φ.compactSet Φ.domain Φ.marks Φ.eval
    (fun n _ => Φ.isCompact n) (fun n _ => Φ.isOpen n)
    (fun n _ => Φ.compact_subset_domain n) (fun n _ => Φ.analytic_eval n)
    (fun n _ a ha => Φ.locally_nonconstant_eval n a (Φ.compact_subset_domain n ha))
    (fun n _ => Φ.critical_marked n) (fun n _ => Φ.mapsTo_eval_compact n)

end MarkedHolomorphicSystem
end WanderingDynamics
