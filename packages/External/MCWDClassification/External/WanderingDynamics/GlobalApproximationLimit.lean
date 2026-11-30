module
public import MCWDClassification.External.WanderingDynamics.RealisationGeometry
public import FunctionTheory.Meromorphic.CompactExhaustion

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- The global meromorphic limit is regular on the trapping disc and all
boundary barriers, and maps them strictly into the trapping disc. -/
theorem exists_meromorphic_limit_with_trapping
    {Φ : MarkedHolomorphicSystem} (Γ : RealisationGeometry Φ)
    (F : ℕ → ℂ → ℂ) (R : ℕ → Set ℂ)
    (hF : ∀ n, MeromorphicOn (F n) univ)
    (hzero : F 0 = fun _ => Γ.centre)
    (herror : ∀ n, AnalyticOnNhd ℂ (fun z => F (n + 1) z - F n z) (Γ.exhaustion n))
    (b : ℕ → ℝ) (hb : Summable b) (hpos : ∀ n, 0 ≤ b n)
    (htotal : (∑' n, b n) < Γ.radius)
    (hbound : ∀ n z, z ∈ Γ.exhaustion n → ‖F (n + 1) z - F n z‖ ≤ b n)
    (hR : ∀ n, R n ⊆ Γ.working n)
    (hRreg : ∀ n, AnalyticOnNhd ℂ (F (n + 1)) (R n))
    (htrap : ∀ n z, z ∈ R n → ‖F (n + 1) z - Γ.centre‖ ≤ b n) :
    ∃ f : ℂ → ℂ,
      MeromorphicOn f univ ∧
      (∀ n, TendstoUniformlyOn F f atTop (Γ.exhaustion n)) ∧
      (∀ n, AnalyticOnNhd ℂ (fun z => f z - F n z) (Γ.exhaustion n)) ∧
      (∀ n z, z ∈ Γ.exhaustion n → AnalyticAt ℂ (F n) z → AnalyticAt ℂ f z) ∧
      AnalyticOnNhd ℂ f (closedBall Γ.centre Γ.radius) ∧
      MapsTo f (closedBall Γ.centre Γ.radius) (ball Γ.centre Γ.radius) ∧
      ∀ n, AnalyticOnNhd ℂ f (R n) ∧ MapsTo f (R n) (ball Γ.centre Γ.radius) := by
  have hcofinal : ∀ P : Set ℂ, IsCompact P → ∃ N, P ⊆ interior (Γ.exhaustion N) := by
    intro P hP
    obtain ⟨N, hN⟩ := Γ.cofinal_interiors P hP
    exact ⟨N, hN N le_rfl⟩
  obtain ⟨f, hfm, hlim, hdiff, hreg, hboundlim⟩ :=
    FunctionTheory.exists_meromorphic_limit_on_compact_exhaustion
      Γ.exhaustion Γ.compact_exhaustion Γ.monotone_exhaustion hcofinal F hF herror b hb hbound
  have hbtail : ∀ n, Summable (fun i => b (n + i)) :=
    fun n => hb.comp_injective (fun i j hij => by omega)
  have htaille : ∀ n, (∑' i, b (n + i)) ≤ ∑' i, b i := by
    intro n
    exact (hbtail n).tsum_le_tsum_of_inj (fun i => n + i)
      (fun i j hij => Nat.add_left_cancel hij) (fun j _ => hpos j) (fun _ => le_rfl) hb
  have htailstep : ∀ n, (∑' i, b (n + 1 + i)) + b n = ∑' i, b (n + i) := by
    intro n
    rw [(hbtail n).tsum_eq_zero_add]
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply tsum_congr
    intro i
    congr 1
    omega
  have hRA : ∀ n, R n ⊆ Γ.exhaustion (n + 1) :=
    fun n => (hR n).trans (subset_closure.trans (Γ.contains_earlier n (n + 1) (by omega)))
  refine ⟨f, hfm, hlim, hdiff, hreg, ?_, ?_, ?_⟩
  · intro z hz
    apply hreg 0 z (Γ.contains_trapping_disc 0 hz)
    rw [hzero]
    exact analyticAt_const
  · intro z hz
    change dist (f z) Γ.centre < Γ.radius
    rw [dist_eq_norm]
    have H := hboundlim 0 z (Γ.contains_trapping_disc 0 hz)
    have H' : ‖f z - Γ.centre‖ ≤ ∑' n, b n := by
      simpa only [hzero, Nat.zero_add] using H
    exact H'.trans_lt htotal
  · intro n
    refine ⟨fun z hz => hreg (n + 1) z (hRA n hz) (hRreg n z hz), ?_⟩
    intro z hz
    change dist (f z) Γ.centre < Γ.radius
    rw [dist_eq_norm]
    calc
      ‖f z - Γ.centre‖ ≤ ‖f z - F (n + 1) z‖ + ‖F (n + 1) z - Γ.centre‖ :=
        by simpa only [dist_eq_norm] using dist_triangle (f z) (F (n + 1) z) Γ.centre
      _ ≤ (∑' i, b (n + 1 + i)) + b n :=
        add_le_add (hboundlim (n + 1) z (hRA n hz)) (htrap n z hz)
      _ = ∑' i, b (n + i) := htailstep n
      _ ≤ ∑' i, b i := htaille n
      _ < Γ.radius := htotal

end WanderingDynamics
