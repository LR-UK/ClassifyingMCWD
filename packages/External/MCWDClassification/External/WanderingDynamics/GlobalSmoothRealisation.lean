module
public import MCWDClassification.External.WanderingDynamics.GlobalApproximationInduction
public import MCWDClassification.External.WanderingDynamics.GlobalApproximationLimit
public import MCWDClassification.External.WanderingDynamics.GlobalCoordinateGluing
public import MCWDClassification.External.WanderingDynamics.GlobalTriangleLimitIdentification
public import MCWDClassification.External.WanderingDynamics.BoundaryInvariantCompacts
public import MCWDClassification.External.WanderingDynamics.TriangleAddendum
public import MCWDClassification.External.WanderingDynamics.PreimageDomainCongruence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter Metric
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- The analytic and smooth part of the escaping realisation construction,
including regular trapping barriers and their accumulating valid preimages.
The Julia and transcendence conclusions are separate dynamical steps. -/
theorem exists_meromorphic_smooth_conjugacy_with_barriers
    (Φ : MarkedHolomorphicSystem) (Γ : RealisationGeometry Φ)
    (hfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (T : InfiniteTriangle Φ) (f : ℂ → ℂ) (Θ : ℂ ≃ₜ ℂ) (Q : ℕ → Set ℂ),
      MeromorphicOn f univ ∧
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      (∀ n,
        AnalyticOnNhd ℂ f (T.neighborhood n).carrier ∧
        closure (T.neighborhood n).carrier ⊆ Γ.working n ∧
        EqOn (Θ : ℂ → ℂ) id (Φ.marks n) ∧
        (∀ a ∈ Φ.compactSet n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        MapsTo Θ (Φ.compactSet n) (T.neighborhood n).carrier ∧
        ∀ a ∈ Φ.compactSet n, f (Θ a) = Θ (Φ.eval n a)) ∧
      AnalyticOnNhd ℂ f (closedBall Γ.centre Γ.radius) ∧
      MapsTo f (closedBall Γ.centre Γ.radius) (ball Γ.centre Γ.radius) ∧
      (∀ n, (Q n).Finite ∧ Q n ⊆ Γ.working n \ Φ.compactSet n ∧
        ∃ R : Set ℂ, IsCompact R ∧ Q n ⊆ interior R ∧
          AnalyticOnNhd ℂ f R ∧ MapsTo f R (ball Γ.centre Γ.radius)) ∧
      ∀ n j₀, Θ '' frontier (Φ.compactSet n) ⊆
        closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T (fun _ => f) n j (Q j)) := by
  classical
  let K := InvariantCompacts.frontiers Φ hfront
  obtain ⟨δ, η, hδ, hη, Htriangle⟩ :=
    exists_triangle_conjugacy_with_preimages_representatives Φ K (fun _ => 0) ε hε
  let b : ℕ → ℝ := fun n => (Γ.radius / 2) / 2 / 2 ^ n
  have hbpos : ∀ n, 0 < b n := by
    intro n
    dsimp only [b]
    exact div_pos (div_pos (div_pos Γ.radius_pos (by norm_num)) (by norm_num)) (by positivity)
  have hbsum : Summable b := summable_geometric_two' (Γ.radius / 2)
  have hbtotal : (∑' n, b n) < Γ.radius := by
    rw [show (∑' n, b n) = Γ.radius / 2 from tsum_geometric_two' (Γ.radius / 2)]
    exact half_lt_self Γ.radius_pos
  obtain ⟨T, F, Q, R, hzero, hF, hU, hclose, hmap, herr, hbound, hbar⟩ :=
    exists_global_approximating_triangle Φ Γ δ η hδ hη b hbpos
  have hR : ∀ n, R n ⊆ Γ.working n := fun n => (hbar n).2.2.2.2.2.1
  have hRreg : ∀ n, AnalyticOnNhd ℂ (F (n + 1)) (R n) :=
    fun n => (hbar n).2.2.2.2.2.2.1
  have htrap : ∀ n z, z ∈ R n → ‖F (n + 1) z - Γ.centre‖ ≤ b n :=
    fun n => (hbar n).2.2.2.2.2.2.2
  obtain ⟨f, hfm, hlim, _, _, hBreg, hBmap, hRlim⟩ :=
    exists_meromorphic_limit_with_trapping Γ F R hF hzero herr b hbsum
      (fun n => (hbpos n).le) hbtotal hbound hR hRreg htrap
  have hpoint : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    intro z
    obtain ⟨N, hN⟩ := Γ.cofinal_interiors {z} isCompact_singleton
    exact (hlim N).tendsto_at (interior_subset (hN N le_rfl (mem_singleton z)))
  obtain ⟨g, θ, Hrows, Hpre⟩ := Htriangle T hclose
  simp only [forall_and] at Hrows
  rcases Hrows with ⟨hg, hglim, hs, hi, hnorm, hmarks, hout, hcomplex, hconj⟩
  have hgf := T.rowLimit_eq_global F f hmap hpoint g hglim
  have hfa : ∀ n, AnalyticOnNhd ℂ f (T.neighborhood n).carrier := fun n =>
    (hg n).congr (T.neighborhood n).isOpen (hgf n)
  have himage : ∀ n, MapsTo (θ n) (Φ.compactSet n) (T.neighborhood n).carrier := by
    intro n a ha
    by_contra hn
    have Hfix := hout n hn
    have He : θ n a = a := (θ n).injective Hfix
    rw [He] at hn
    exact hn ((T.neighborhood n).contains_compact ha)
  have hdisp : ∀ n a, a ∈ Φ.compactSet n → ‖θ n a - a‖ ≤ ε n := by
    intro n a _
    have H := FunctionTheory.norm_iteratedFDeriv_le_of_finiteSmoothNormOn_le
      (hε n).le (hnorm n) (n := 0) le_rfl (z := a) (mem_univ a)
    simpa only [norm_iteratedFDeriv_zero] using H
  have hconjglobal : ∀ n a, a ∈ Φ.compactSet n → f (θ n a) = θ (n + 1) (Φ.eval n a) := by
    intro n a ha
    rw [← hgf n (himage n ha)]
    exact hconj n ha
  obtain ⟨Θ, hΘs, hΘi, hΘ, _, Hmodel⟩ :=
    exists_glued_model_conjugacy Γ T (fun n => (hU n).2) f θ ε
      hs hi hout hmarks hdisp hcomplex himage hconjglobal
  have hQ : ∀ j q, q ∈ K.compactSet j →
      infEDist q (Q j) ≤ ENNReal.ofReal (η j (T.finitePart j)) := by
    intro j q hq
    exact (mem_thickening_iff_infEDist_lt.mp ((hbar j).2.2.1 hq)).le
  refine ⟨T, f, Θ, Q, hfm, hΘs, hΘi, ?_, hBreg, hBmap, ?_, ?_⟩
  · intro n
    exact ⟨hfa n, (hU n).2, Hmodel n⟩
  · intro n
    exact ⟨(hbar n).1, (hbar n).2.1, R n, (hbar n).2.2.2.1,
      (hbar n).2.2.2.2.1, (hRlim n).1, (hRlim n).2⟩
  · intro n j₀
    rintro z ⟨a, ha, rfl⟩
    rw [hΘ n ((T.neighborhood n).contains_compact
      ((Φ.isCompact n).isClosed.frontier_subset ha))]
    have H := Hpre Q hQ n j₀ ⟨a, ha, rfl⟩
    apply (closure_mono ?_) H
    apply iUnion_mono
    intro j
    apply iUnion_mono
    intro _
    exact finitePreimageOnDomains_mono_of_eqOn T g (fun _ => f) hgf n j (Q j)

end WanderingDynamics
