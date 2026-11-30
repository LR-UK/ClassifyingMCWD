module
public import MCWDClassification.External.WanderingDynamics.GlobalSmoothRealisation
public import MCWDClassification.External.WanderingDynamics.MeromorphicTrapping
public import MCWDClassification.External.WanderingDynamics.MeromorphicEscape
public import MCWDClassification.External.WanderingDynamics.NonrationalRealisation
public import FunctionTheory.Meromorphic.ExponentialNonrational

@[expose] public section

open Set Filter Metric
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- The complete escaping realisation for a nonempty model family, including
transcendence, valid escaping orbits, Fatou interiors and Julia boundaries. -/
theorem exists_transcendental_escaping_realisation_of_nonempty
    (Φ : MarkedHolomorphicSystem) (Γ : RealisationGeometry Φ)
    (hfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hne : ∃ n, (Φ.compactSet n).Nonempty) :
    ∃ (G : PlaneMeromorphicMap) (Θ : ℂ ≃ₜ ℂ),
      (¬ FunctionTheory.IsRationalMeromorphic G.representative) ∧
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      ∀ n,
        EqOn (Θ : ℂ → ℂ) id (Φ.marks n) ∧
        (∀ a ∈ Φ.compactSet n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        (∀ a ∈ Φ.compactSet n, G.representative (Θ a) = Θ (Φ.eval n a)) ∧
        Θ '' Φ.compactSet n ⊆ G.escapingSet ∧
        ComplexDynamics.EscapesUniformlyOn G.representative (Θ '' Φ.compactSet n) ∧
        interior (Θ '' Φ.compactSet n) ⊆ G.fatouSet ∧
        frontier (Θ '' Φ.compactSet n) ⊆ G.juliaSet := by
  obtain ⟨T, f, Θ, Q, hfm, hΘs, hΘi, H, hBreg, hBmap, hbar, hpre⟩ :=
    exists_meromorphic_smooth_conjugacy_with_barriers Φ Γ hfront ε hε
  simp only [forall_and] at H
  rcases H with ⟨hfa, hUW, hmarks, hdisp, hcomplex, himage, hconj⟩
  obtain ⟨g, hgnf, _, hgn⟩ := FunctionTheory.exists_normal_meromorphic_representative hfm
  let G : PlaneMeromorphicMap := ⟨g, hgnf⟩
  have hregular : ∀ z, AnalyticAt ℂ f z → AnalyticAt ℂ g z :=
    fun z hz => hz.congr (hgn z hz).symm
  have hfg : ∀ n, EqOn f g (T.neighborhood n).carrier :=
    fun n z hz => (hgn z (hfa n z hz)).eq_of_nhds.symm
  have hU : ∀ n, (T.neighborhood n).carrier ⊆ G.regularSet :=
    fun n z hz => hregular z (hfa n z hz)
  let B : Set ℂ := closedBall Γ.centre Γ.radius
  have hB : B ⊆ G.regularSet := fun z hz => hregular z (hBreg z hz)
  have hBB : MapsTo g B B := by
    intro z hz
    rw [(hgn z (hBreg z hz)).eq_of_nhds]
    exact ball_subset_closedBall (hBmap hz)
  have hQreg : ∀ j, Q j ⊆ G.regularSet := by
    intro j z hz
    obtain ⟨R, _, hQR, hRa, _⟩ := (hbar j).2.2
    exact hregular z (hRa z (interior_subset (hQR hz)))
  have hQB : ∀ j, MapsTo g (Q j) B := by
    intro j z hz
    obtain ⟨R, _, hQR, hRa, hRM⟩ := (hbar j).2.2
    have hzR := interior_subset (hQR hz)
    rw [(hgn z (hRa z hzR)).eq_of_nhds]
    exact ball_subset_closedBall (hRM hzR)
  have hconjG : ∀ n a, a ∈ Φ.compactSet n → g (Θ a) = Θ (Φ.eval n a) := by
    intro n a ha
    rw [← hfg n (himage n ha)]
    exact hconj n a ha
  let K : ℕ → Set ℂ := fun n => Θ '' Φ.compactSet n
  have hKreg : ∀ n, K n ⊆ G.regularSet := by
    intro n z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact hU n (himage n ha)
  have hKmap : ∀ n, MapsTo G.representative (K n) (K (n + 1)) := by
    intro n z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨Φ.eval n a, Φ.mapsTo_eval_compact n ha, (hconjG n a ha).symm⟩
  have hKW : ∀ n, K n ⊆ Γ.working n := by
    intro n z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact hUW n (subset_closure (himage n ha))
  have hQW : ∀ j, Q j ⊆ Γ.working j :=
    fun j z hz => ((hbar j).2.1 hz).1
  have hQBnorm : ∀ j q, q ∈ Q j → ‖g q‖ ≤ Γ.radius + ‖Γ.centre‖ := by
    intro j q hq
    have hd : ‖g q - Γ.centre‖ ≤ Γ.radius := by
      simpa only [B, mem_closedBall, dist_eq_norm] using hQB j hq
    linarith [norm_le_norm_sub_add (g q) Γ.centre]
  have hnonrat := not_rational_of_realisation_barriers Γ T (fun _ => f) Θ g hgnf
    hKW hKmap Q hQW (Γ.radius + ‖Γ.centre‖) hQBnorm hpre hne
  have hKescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K n, R < ‖z‖ := by
    intro R
    filter_upwards [Γ.escape R] with n hn
    exact fun z hz => hn z (hKW n hz)
  have Hfamily := G.escaping_family K hKreg hKmap hKescape
  have hpretrap : ∀ n j,
      finitePreimageOnDomains T (fun _ => f) n j (Q j) ⊆
        G.validOrbitSet ∩ ComplexDynamics.trappedSet G.representative B := by
    intro n j
    apply (finitePreimageOnDomains_mono_of_eqOn T (fun _ => f) (fun _ => g) hfg n j (Q j)).trans
    exact G.finitePreimage_subset_valid_trapped T hU hB hBB (hQreg j) (hQB j) n j
  refine ⟨G, Θ, hnonrat, hΘs, hΘi, ?_⟩
  intro n
  refine ⟨hmarks n, hdisp n, hcomplex n, hconjG n,
    (Hfamily n).1, (Hfamily n).2.1, (Hfamily n).2.2, ?_⟩
  intro z hz
  have hzK : z ∈ K n :=
    ((Φ.isCompact n).image Θ.continuous).isClosed.frontier_subset hz
  apply G.mem_juliaSet_of_escape_of_closure_trappedSet (B := B)
    (isCompact_closedBall Γ.centre Γ.radius) ((Hfamily n).1 hzK)
  have Hp := hpre n 0
  rw [Θ.image_frontier] at Hp
  apply (closure_mono ?_) (Hp hz)
  intro w hw
  obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hw
  exact hpretrap n j hj

/-- The complete escaping construction, including an empty model family.
For the empty family the exponential and the identity coordinates suffice. -/
theorem exists_transcendental_escaping_realisation_with_geometry
    (Φ : MarkedHolomorphicSystem) (Γ : RealisationGeometry Φ)
    (hfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (G : PlaneMeromorphicMap) (Θ : ℂ ≃ₜ ℂ),
      (¬ FunctionTheory.IsRationalMeromorphic G.representative) ∧
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      ∀ n,
        EqOn (Θ : ℂ → ℂ) id (Φ.marks n) ∧
        (∀ a ∈ Φ.compactSet n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        (∀ a ∈ Φ.compactSet n, G.representative (Θ a) = Θ (Φ.eval n a)) ∧
        Θ '' Φ.compactSet n ⊆ G.escapingSet ∧
        ComplexDynamics.EscapesUniformlyOn G.representative (Θ '' Φ.compactSet n) ∧
        interior (Θ '' Φ.compactSet n) ⊆ G.fatouSet ∧
        frontier (Θ '' Φ.compactSet n) ⊆ G.juliaSet := by
  classical
  by_cases hne : ∃ n, (Φ.compactSet n).Nonempty
  · exact exists_transcendental_escaping_realisation_of_nonempty Φ Γ hfront ε hε hne
  · have he : ∀ n, Φ.compactSet n = ∅ := by
      intro n
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hne ⟨n, z, hz⟩
    let G : PlaneMeromorphicMap := {
      representative := Complex.exp
      normal := fun z _ => (Complex.differentiable_exp.analyticAt z).meromorphicNFAt
    }
    refine ⟨G, Homeomorph.refl ℂ, FunctionTheory.not_rational_meromorphic_exp,
      contDiff_id, contDiff_id, ?_⟩
    intro n
    simp [he n, Homeomorph.refl_apply, Set.EqOn, ComplexDynamics.EscapesUniformlyOn]

/-- Escaping marked holomorphic dynamics on disjoint compact sets are
realised by a transcendental meromorphic map after an arbitrarily small
smooth change of coordinates. No auxiliary geometric hypothesis is imposed. -/
theorem exists_transcendental_escaping_realisation
    (Φ : MarkedHolomorphicSystem)
    (hdis : Pairwise (fun i j => Disjoint (Φ.compactSet i) (Φ.compactSet j)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Φ.compactSet n, R < ‖z‖)
    (hfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (G : PlaneMeromorphicMap) (Θ : ℂ ≃ₜ ℂ),
      (¬ FunctionTheory.IsRationalMeromorphic G.representative) ∧
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      ∀ n,
        EqOn (Θ : ℂ → ℂ) id (Φ.marks n) ∧
        (∀ a ∈ Φ.compactSet n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        (∀ a ∈ Φ.compactSet n, G.representative (Θ a) = Θ (Φ.eval n a)) ∧
        Θ '' Φ.compactSet n ⊆ G.escapingSet ∧
        ComplexDynamics.EscapesUniformlyOn G.representative (Θ '' Φ.compactSet n) ∧
        interior (Θ '' Φ.compactSet n) ⊆ G.fatouSet ∧
        frontier (Θ '' Φ.compactSet n) ⊆ G.juliaSet := by
  obtain ⟨Γ⟩ := exists_realisation_geometry Φ hdis hescape
  exact exists_transcendental_escaping_realisation_with_geometry Φ Γ hfront ε hε

end WanderingDynamics
