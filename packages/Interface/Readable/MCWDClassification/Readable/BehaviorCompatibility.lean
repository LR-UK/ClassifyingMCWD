module
public import MCWDClassification.Readable.PlaneOrbitGeometry
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar.Implementation
open Set Function Filter Topology TopologicalSpace
open scoped ENNReal BigOperators

theorem IsInfinitesimallyContracting_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallyContracting f U ↔ MCWDClassificationLegacy.IsInfinitesimallyContracting f U := by
  unfold IsInfinitesimallyContracting MCWDClassificationLegacy.IsInfinitesimallyContracting
  simp only [orbitLambda_eq f hf hU]

theorem IsInfinitesimallySemiContracting_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallySemiContracting f U ↔ MCWDClassificationLegacy.IsInfinitesimallySemiContracting f U := by
  unfold IsInfinitesimallySemiContracting MCWDClassificationLegacy.IsInfinitesimallySemiContracting
  simp only [orbitLambda_eq f hf hU]

theorem IsInfinitesimallyEventuallyIsometric_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsInfinitesimallyEventuallyIsometric f U ↔ MCWDClassificationLegacy.IsInfinitesimallyEventuallyIsometric f U := by
  unfold IsInfinitesimallyEventuallyIsometric MCWDClassificationLegacy.IsInfinitesimallyEventuallyIsometric
  simp only [orbitLambda_eq f hf hU]

theorem IsEssentiallyThin_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsEssentiallyThin f U ↔ MCWDClassificationLegacy.IsEssentiallyThin f U := by
  unfold IsEssentiallyThin MCWDClassificationLegacy.IsEssentiallyThin
  simp only [orbitRadius_eq f hf hU]

theorem IsEssentiallyThick_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsEssentiallyThick f U ↔ MCWDClassificationLegacy.IsEssentiallyThick f U := by
  unfold IsEssentiallyThick MCWDClassificationLegacy.IsEssentiallyThick IsEssentiallyThin MCWDClassificationLegacy.IsEssentiallyThin
  simp only [orbitRadius_eq f hf hU]

theorem IsGloballyContracting_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsGloballyContracting f U ↔ MCWDClassificationLegacy.IsGloballyContracting f U := by
  unfold IsGloballyContracting MCWDClassificationLegacy.IsGloballyContracting
  simp only [orbitDistance_eq f hf hU]

theorem IsGloballySemiContracting_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsGloballySemiContracting f U ↔ MCWDClassificationLegacy.IsGloballySemiContracting f U := by
  unfold IsGloballySemiContracting MCWDClassificationLegacy.IsGloballySemiContracting EventuallyCoincident MCWDClassificationLegacy.EventuallyCoincident
  simp only [orbitDistance_eq f hf hU]

theorem IsGloballyEventuallyIsometric_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsGloballyEventuallyIsometric f U ↔ MCWDClassificationLegacy.IsGloballyEventuallyIsometric f U := by
  unfold IsGloballyEventuallyIsometric MCWDClassificationLegacy.IsGloballyEventuallyIsometric EventuallyCoincident MCWDClassificationLegacy.EventuallyCoincident
  simp only [orbitDistance_eq f hf hU]

theorem IsLocallyEventuallyIsometric_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsLocallyEventuallyIsometric f U ↔ MCWDClassificationLegacy.IsLocallyEventuallyIsometric f U := by
  unfold IsLocallyEventuallyIsometric MCWDClassificationLegacy.IsLocallyEventuallyIsometric EventuallyCoincident MCWDClassificationLegacy.EventuallyCoincident
  simp only [orbitDistance_eq f hf hU]

theorem HasEventualConnectivity_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (c : ℕ∞) :
    HasEventualConnectivity f U c ↔ MCWDClassificationLegacy.HasEventualConnectivity f U c := by
  unfold HasEventualConnectivity MCWDClassificationLegacy.HasEventualConnectivity
  have he (n : ℕ) : connectivity (forwardDomain f U n) =
      MCWDClassificationLegacy.connectivity (MCWDClassificationLegacy.forwardDomain f U n) := by
    exact congrArg connectivity (forwardDomain_eq f hf hU n)
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (he n).symm.trans (hN n hn)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (he n).trans (hN n hn)⟩

/-- The three distance alternatives exhaust noncoalescing pairs in every wandering
Fatou component. This is the general part of the existing orbit-distance argument. -/
theorem orbitDistance_alternatives (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U)
    (hne : ¬ EventuallyCoincident f z w) :
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∨
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
        ∀ n, c < orbitDistance f U n z w) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, orbitDistance f U n z w = c) := by
  classical
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  let e := g.wanderingPointEquiv H (g.wanderingBasePoint H)
  have hd (n : ℕ) : orbitDistance f U n z w = F.orbitDistance n (e z) (e w) :=
    (orbitDistance_eq f hf hU n z w).trans
      (MCWDClassification.Plain.orbitDistance_model f hf H n z w)
  have hn : ¬ F.EventuallyCoincident (e z) (e w) :=
    fun h => hne ((MCWDClassification.Plain.eventuallyCoincident_model f hf H z w).mpr h)
  have ht :
      Tendsto (fun n => F.orbitDistance n (e z) (e w)) atTop (𝓝 0) ∨
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n (e z) (e w)) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n (e z) (e w)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n (e z) (e w) = c) := by
    by_cases hzero : Tendsto (fun n => F.orbitDistance n (e z) (e w)) atTop (𝓝 0)
    · exact Or.inl hzero
    · apply Or.inr
      by_cases he : ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n (e z) (e w) = c
      · exact Or.inr ((F.eventually_constant_distance_iff_positive_constant (e z) (e w)
          (fun n h => hn ⟨n,h⟩)).mp he)
      · exact Or.inl ⟨F.orbitDistanceLimit (e z) (e w),
          (F.orbitDistanceLimit_pos_iff_not_contracting (e z) (e w)).mpr hzero,
          F.orbitDistance_tendsto_limit (e z) (e w),
          (F.not_eventually_constant_distance_iff_limit_lt (e z) (e w)).mp he⟩
  simpa only [hd] using ht

/-- For a noncoalescing pair in a wandering component, any eventually
constant orbit distance is a positive eventually constant distance. -/
theorem orbitDistance_eventually_constant_positive (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U)
    (hne : ¬ EventuallyCoincident f z w)
    (he : ∃ c : ℝ, ∀ᶠ n in atTop, orbitDistance f U n z w = c) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, orbitDistance f U n z w = c := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  let e := g.wanderingPointEquiv H (g.wanderingBasePoint H)
  have hd (n : ℕ) : orbitDistance f U n z w = F.orbitDistance n (e z) (e w) :=
    (orbitDistance_eq f hf hU n z w).trans
      (MCWDClassification.Plain.orbitDistance_model f hf H n z w)
  have hn : ¬ F.EventuallyCoincident (e z) (e w) :=
    fun h => hne ((MCWDClassification.Plain.eventuallyCoincident_model f hf H z w).mpr h)
  have hsys : ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n (e z) (e w) = c := by
    simpa only [hd] using he
  have hp := (F.eventually_constant_distance_iff_positive_constant (e z) (e w)
    (fun n h => hn ⟨n, h⟩)).mp hsys
  simpa only [hd] using hp

/-- Coalescing pairs have eventually zero orbit distance. -/
theorem orbitDistance_eventually_zero_of_coincident (f : ℂ → ℂ)
    (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
    (z w : U) (h : EventuallyCoincident f z w) :
    ∀ᶠ n in atTop, orbitDistance f U n z w = 0 := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let F := g.wanderingModel H
  let e := g.wanderingPointEquiv H (g.wanderingBasePoint H)
  have hn : F.EventuallyCoincident (e z) (e w) :=
    (MCWDClassification.Plain.eventuallyCoincident_model f hf H z w).mp h
  have hd (n : ℕ) : orbitDistance f U n z w = F.orbitDistance n (e z) (e w) :=
    (orbitDistance_eq f hf hU n z w).trans
      (MCWDClassification.Plain.orbitDistance_model f hf H n z w)
  simpa only [hd] using hn.eventually_distance_zero

/-- Positive distance at every time is equivalent to never coalescing. -/
theorem orbitDistance_pos_iff_not_eventuallyCoincident (f : ℂ → ℂ)
    (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U) :
    (∀ n, 0 < orbitDistance f U n z w) ↔ ¬ EventuallyCoincident f z w := by
  constructor
  · intro hp he
    obtain ⟨n, hn⟩ := (orbitDistance_eventually_zero_of_coincident f hf hU z w he).exists
    exact (ne_of_gt (hp n)) hn
  · intro hne n
    let g := MCWDClassificationLegacy.meromorphicMap f hf
    have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
    let F := g.wanderingModel H
    let e := g.wanderingPointEquiv H (g.wanderingBasePoint H)
    have hn : ¬ F.EventuallyCoincident (e z) (e w) :=
      fun h => hne ((MCWDClassification.Plain.eventuallyCoincident_model f hf H z w).mpr h)
    have hd : orbitDistance f U n z w = F.orbitDistance n (e z) (e w) :=
      (orbitDistance_eq f hf hU n z w).trans
        (MCWDClassification.Plain.orbitDistance_model f hf H n z w)
    rw [hd]
    exact MCWDClassification.coverDistance_pos_of_ne (F.discCover n)
      (fun h => hn ⟨n, h⟩)

/-- An eventually constant positive distance rules out coalescence by itself. -/
theorem orbitDistance_positive_constant_not_coincident (f : ℂ → ℂ)
    (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, orbitDistance f U n z w = c) :
    ¬ EventuallyCoincident f z w := by
  intro h
  obtain ⟨n, hn0, hnc⟩ :=
    ((orbitDistance_eventually_zero_of_coincident f hf hU z w h).and he).exists
  exact (ne_of_gt hc) (hnc.symm.trans hn0)

/-- The same explicit bimodal conditions are used throughout; this adapter
only identifies the public and implementation orbit distances. -/
theorem IsBimodal_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsBimodal f U ↔ MCWDClassificationLegacy.IsBimodal f U := by
  unfold IsBimodal MCWDClassificationLegacy.IsBimodal
  simp only [orbitDistance_eq f hf hU]

/-- The same explicit trimodal conditions are used throughout; only the
orbit-distance representation is transported. -/
theorem IsTrimodal_iff (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    IsTrimodal f U ↔ MCWDClassificationLegacy.IsTrimodal f U := by
  unfold IsTrimodal MCWDClassificationLegacy.IsTrimodal
  simp only [orbitDistance_eq f hf hU]

/-- Every pair in a wandering Fatou component has exactly one distance behaviour:
nontrivial contraction (0), strict positive-limit convergence (1), positive eventual
constancy (2), or eventual coincidence (3). -/
theorem orbitDistance_exactly_one_mode (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U) :
    ∃! mode : Fin 4, match mode.val with
      | 0 => Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
          (∀ n, 0 < orbitDistance f U n z w)
      | 1 => ∃ c : ℝ, 0 < c ∧
          Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
            ∀ n, c < orbitDistance f U n z w
      | 2 => ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, orbitDistance f U n z w = c
      | _ => EventuallyCoincident f z w := by
  classical
  let A : Prop := Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < orbitDistance f U n z w)
  let B : Prop := ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      ∀ n, c < orbitDistance f U n z w
  let C : Prop := ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, orbitDistance f U n z w = c
  let E : Prop := EventuallyCoincident f z w
  have hAB : ¬ (A ∧ B) := by
    rintro ⟨⟨hz, _⟩, c, hc, ht, _⟩
    exact (ne_of_gt hc) (tendsto_nhds_unique ht hz)
  have hAC : ¬ (A ∧ C) := by
    rintro ⟨⟨hz, _⟩, c, hc, he⟩
    have ht : Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) :=
      (tendsto_congr' he).mpr tendsto_const_nhds
    exact (ne_of_gt hc) (tendsto_nhds_unique ht hz)
  have hBC : ¬ (B ∧ C) := by
    rintro ⟨⟨a, _, ht, hs⟩, c, _, he⟩
    have hct : Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) :=
      (tendsto_congr' he).mpr tendsto_const_nhds
    have hac : a = c := tendsto_nhds_unique ht hct
    obtain ⟨n, hn⟩ := he.exists
    have hlt := hs n
    rw [hn, hac] at hlt
    exact (lt_irrefl c) hlt
  have hAE : ¬ (A ∧ E) := by
    rintro ⟨⟨_, hp⟩, he⟩
    exact (orbitDistance_pos_iff_not_eventuallyCoincident f hf hU z w).mp hp he
  have hBE : ¬ (B ∧ E) := by
    rintro ⟨⟨c, hc, _, hs⟩, he⟩
    exact (orbitDistance_pos_iff_not_eventuallyCoincident f hf hU z w).mp
      (fun n => lt_trans hc (hs n)) he
  have hCE : ¬ (C ∧ E) := by
    rintro ⟨⟨c, hc, ht⟩, he⟩
    exact orbitDistance_positive_constant_not_coincident f hf hU z w hc ht he
  change ∃! mode : Fin 4, match mode.val with
    | 0 => A | 1 => B | 2 => C | _ => E
  have hex : ∃ mode : Fin 4, match mode.val with
      | 0 => A | 1 => B | 2 => C | _ => E := by
    by_cases he : E
    · exact ⟨3, he⟩
    · rcases orbitDistance_alternatives f hf hU z w he with hz | hs | hc
      · exact ⟨0, hz, (orbitDistance_pos_iff_not_eventuallyCoincident f hf hU z w).mpr he⟩
      · exact ⟨1, hs⟩
      · exact ⟨2, hc⟩
  obtain ⟨mode, hmode⟩ := hex
  refine ⟨mode, hmode, ?_⟩
  intro other hother
  fin_cases mode <;> fin_cases other <;> simp_all

end MCWDClassificationPalomar.Implementation
