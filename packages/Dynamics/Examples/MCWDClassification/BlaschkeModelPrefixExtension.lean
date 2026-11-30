module
public import MCWDClassification.BlaschkeModelPrefixes

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification.ModelHolePrefix

/-- Successive source stages preserve old parameter/radius values and old
hole components; every newly added part avoids the new inner disc. -/
def Extends {m : ℕ} (S : ModelHolePrefix m) (T : ModelHolePrefix (m + 1)) : Prop :=
  (∀ k < m, T.parameter k = S.parameter k) ∧
  (∀ k < m, T.radius k = S.radius k) ∧
  (∀ k ≤ m, (S.holes k).holes ⊆ (T.holes k).holes) ∧
  (∀ k ≤ m, Disjoint ((T.holes k).support \ (S.holes k).support)
    (ball (0 : ℂ) (T.radius m))) ∧
  (modelBlaschkeCritical (T.parameter m) : ℂ) ∉ (S.holes m).support

/-- Every valid finite prefix has a valid next prefix, with all choices
made from the source's radius/parameter and complete finite-stage lemmas. -/
theorem exists_next {m : ℕ} (S : ModelHolePrefix m) :
    ∃ T : ModelHolePrefix (m + 1), S.Extends T := by
  classical
  obtain ⟨r, hr0, hr1, hrlower, hrold, hFR, hrinit⟩ := S.exists_radius
  obtain ⟨α, hα0, hα1, hαlower, hαold, hcrit, hinj⟩ := S.exists_parameter hr1
  obtain ⟨P, hFH, hpreP, hnewP, hcP, hzeroP, _⟩ := exists_model_hole_stage_extension
    S.parameter S.holes m (fun k hk => S.parameter_mem k hk) S.preimage S.critical
    hα0 hα1 hr0 hr1 hinj hcrit hFR (S.zero m le_rfl)
  let p := Function.update S.parameter m α
  let q := Function.update S.radius m r
  have hplow : ∀ k < m, p k = S.parameter k := by
    intro k hk
    exact Function.update_of_ne (by omega : k ≠ m) α S.parameter
  have hqlow : ∀ k < m, q k = S.radius k := by
    intro k hk
    exact Function.update_of_ne (by omega : k ≠ m) r S.radius
  have hptop : p m = α := Function.update_self _ _ _
  have hqtop : q m = r := Function.update_self _ _ _
  let T : ModelHolePrefix (m + 1) :=
    { parameter := p
      radius := q
      holes := P
      parameter_mem := by
        intro k hk
        by_cases hkm : k = m
        · rw [hkm, hptop]
          exact ⟨hα0, hα1⟩
        · rw [hplow k (by omega)]
          exact S.parameter_mem k (by omega)
      radius_mem := by
        intro k hk
        by_cases hkm : k = m
        · rw [hkm, hqtop]
          exact ⟨hr0, hr1⟩
        · rw [hqlow k (by omega)]
          exact S.radius_mem k (by omega)
      parameter_strict := by
        intro i j hij hj
        by_cases hjm : j = m
        · subst j
          rw [hptop, hplow i (by omega)]
          exact hαold i (by omega)
        · rw [hplow i (by omega), hplow j (by omega)]
          exact S.parameter_strict i j hij (by omega)
      radius_strict := by
        intro i j hij hj
        by_cases hjm : j = m
        · subst j
          rw [hqtop, hqlow i (by omega)]
          exact hrold i (by omega)
        · rw [hqlow i (by omega), hqlow j (by omega)]
          exact S.radius_strict i j hij (by omega)
      parameter_lower := by
        intro k hk
        by_cases hkm : k = m
        · rw [hkm, hptop]
          exact hαlower
        · rw [hplow k (by omega)]
          exact S.parameter_lower k (by omega)
      radius_lower := by
        intro k hk
        by_cases hkm : k = m
        · rw [hkm, hqtop]
          exact hrlower
        · rw [hqlow k (by omega)]
          exact S.radius_lower k (by omega)
      radius_initial := by
        intro _
        by_cases hm : m = 0
        · subst m
          change Function.update S.radius 0 r 0 = 1 / 2
          rw [Function.update_self]
          exact hrinit rfl
        · rw [hqlow 0 (by omega)]
          exact S.radius_initial (by omega)
      initial_empty := by intro h; omega
      injective := by
        intro k hk
        by_cases hkm : k = m
        · rw [hkm, hptop, hqtop]
          exact hinj
        · rw [hplow k (by omega), hqlow k (by omega)]
          exact S.injective k (by omega)
      preimage := fun k hk => hpreP k (by omega)
      critical := fun k hk => hcP k (by omega)
      zero := hzeroP }
  refine ⟨T, hplow, hqlow, hFH, ?_, ?_⟩
  · intro k hk
    change Disjoint ((P k).support \ (S.holes k).support) (ball (0 : ℂ) (q m))
    rw [hqtop]
    exact hnewP k hk
  · change (modelBlaschkeCritical (p m) : ℂ) ∉ (S.holes m).support
    rw [hptop]
    intro hcold
    exact (not_le_of_gt hcrit) (mem_closedBall_zero_iff.mp (hFR hcold))

/-- Construct an actual compatible infinite trajectory of finite stages,
starting from the empty prefix. No infinite-stage invariant is assumed. -/
theorem exists_prefix_sequence :
    ∃ Q : ∀ m, ModelHolePrefix m, Q 0 = empty ∧ ∀ m, (Q m).Extends (Q (m + 1)) := by
  classical
  let Q : ∀ m, ModelHolePrefix m := Nat.rec empty
    (fun _ S => (exists_next S).choose)
  refine ⟨Q, rfl, ?_⟩
  intro m
  change (Q m).Extends (exists_next (Q m)).choose
  exact (exists_next (Q m)).choose_spec

end MCWDClassification.ModelHolePrefix
