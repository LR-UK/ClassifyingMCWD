module
public import MCWDClassification.External.WanderingDynamics.FiniteRows
public import MCWDClassification.External.WanderingDynamics.InvariantCompacts
public import FunctionTheory.Analytic.FinitePreimageStability
public import Mathlib.Algebra.Order.Field.Pi

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- A finite row's preimage guarantee for every sufficiently close future
system. The target set approximates the original compact at the terminal row. -/
def RowPreimageProperty {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K : InvariantCompacts Φ) (T : FiniteTriangle Φ j) (S : TriangleState T)
    (n : Fin j) (δ ρ : ℝ) : Prop :=
  ∀ (f : ℕ → ℂ → ℂ) (P : Set ℂ),
    (∀ m < j, AnalyticOnNhd ℂ (f m) (T.rowDomainAt m)) →
    (∀ m < j, ∀ z ∈ T.rowDomainAt m, ‖T.referenceMap m z - f m z‖ ≤ ρ) →
    (∀ q ∈ K.compactSet j, infEDist q P ≤ ENNReal.ofReal δ) →
    ∀ a ∈ K.compactSet n, ∃ z : ℂ,
      (∀ l < j - n, FunctionTheory.finiteComposition (fun k => f (n + k)) l z ∈
        T.rowDomainAt (n + l)) ∧
      FunctionTheory.finiteComposition (fun k => f (n + k)) (j - n) z ∈ P ∧
      dist (S.coordinateAt n a) z < (1 : ℝ) / (j + 1 : ℕ)

theorem RowPreimageProperty.mono {Φ : MarkedHolomorphicSystem} {j : ℕ}
    {K : InvariantCompacts Φ} {T : FiniteTriangle Φ j} {S : TriangleState T}
    {n : Fin j} {δ ρ δ' ρ' : ℝ} (H : RowPreimageProperty K T S n δ ρ)
    (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    RowPreimageProperty K T S n δ' ρ' := by
  intro f P hf hclose hP
  exact H f P hf (fun m hm z hz => (hclose m hm z hz).trans hρ)
    (fun q hq => (hP q hq).trans (ENNReal.ofReal_le_ofReal hδ))

/-- At a fixed finite triangle and conjugacy, a row's preimage property
uses the invariant compact sequence only at its starting row and at the
terminal row. This is the finite-prefix observation in Proposition 4.6. -/
theorem RowPreimageProperty.congr_invariant_compacts
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    {K L : InvariantCompacts Φ} {T : FiniteTriangle Φ j}
    {S : TriangleState T} (n : Fin j) (δ ρ : ℝ)
    (hstart : K.compactSet n = L.compactSet n)
    (hterminal : K.compactSet j = L.compactSet j) :
    RowPreimageProperty K T S n δ ρ ↔
      RowPreimageProperty L T S n δ ρ := by
  simp only [RowPreimageProperty, hstart, hterminal]

/-- The finite preimage observation exists for each row in a conjugacy state. -/
theorem exists_row_preimage_observation {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K : InvariantCompacts Φ) (T : FiniteTriangle Φ j) (S : TriangleState T) (n : Fin j) :
    ∃ δ > 0, ∃ ρ > 0, RowPreimageProperty K T S n δ ρ := by
  classical
  let N : ℕ := j - n
  let g : ℕ → ℂ → ℂ := fun l => T.referenceMap (n + l)
  let U : ℕ → Set ℂ := fun l => T.rowDomainAt (n + l)
  let A : ℕ → Set ℂ := fun l => K.currentSet S (n + l)
  have hindex : ∀ l < N, (n : ℕ) + l < j := by
    intro l hl
    dsimp [N] at hl
    omega
  have hA0 : A 0 = K.currentSet S n := by simp only [A, Nat.add_zero]
  have hstep : ∀ l < N, MapsTo (g l) (A l) (A (l + 1)) := by
    intro l hl
    have hm := hindex l hl
    have H := K.mapsTo_currentSet S ⟨n + l, hm⟩
    simpa only [g, A, FiniteTriangle.referenceMap, dite_eq_left hm, Nat.add_assoc] using H
  have hmap : ∀ l ≤ N, MapsTo (FunctionTheory.finiteComposition g l) (K.currentSet S n) (A l) := by
    intro l hl
    have H := FunctionTheory.mapsTo_finiteComposition g A l
      (fun m hm => hstep m (hm.trans_le hl))
    rwa [hA0] at H
  have hAU : ∀ l < N, A l ⊆ U l := by
    intro l hl
    have hm := hindex l hl
    simpa only [A, U, T.rowDomainAt_fin ⟨n + l, hm⟩] using
      K.currentSet_subset_domain S ⟨n + l, hm⟩
  have hEnd : A N = K.compactSet j := by
    have hnN : (n : ℕ) + N = j := by dsimp [N]; omega
    dsimp [A]
    rw [hnN]
    exact K.currentSet_terminal S
  have htarget : MapsTo (FunctionTheory.finiteComposition g N) (K.currentSet S n) (K.compactSet j) := by
    rw [← hEnd]
    exact hmap N le_rfl
  have hnc : ∀ a ∈ K.currentSet S n, ∀ l < N,
      ¬ ∀ᶠ z in 𝓝 (FunctionTheory.finiteComposition g l a),
        g l z = g l (FunctionTheory.finiteComposition g l a) := by
    intro a ha l hl
    have hm := hindex l hl
    have hx := K.currentSet_subset_modelImage S (n + l) (hmap l hl.le ha)
    have H := S.locally_nonconstant_current ⟨n + l, hm⟩
    have Hcoord := S.coordinateAt_castSucc ⟨n + l, hm⟩
    rw [Hcoord] at hx
    have Hnc := H _ hx
    simpa only [g, FiniteTriangle.referenceMap, dite_eq_left hm] using Hnc
  obtain ⟨W, hW, hKW, hWc, δ, hδ, ρ, hρ, H⟩ :=
    FunctionTheory.exists_finite_composition_preimage_stability g U N
      (K.isCompact_currentSet S n) (fun l _ => T.isOpen_rowDomainAt (n + l))
      (fun l hl => T.analytic_referenceMap (n + l) (hindex l hl))
      (fun l hl a ha => hAU l hl (hmap l hl.le ha)) hnc
      (show (0 : ℝ) < 1 / (j + 1 : ℕ) by positivity)
  refine ⟨δ, hδ, ρ, hρ, ?_⟩
  intro f P hf hclose hP a ha
  have Hf := H (fun l => f (n + l)) P
    (fun l hl => hf (n + l) (hindex l hl))
    (fun l hl z hz => hclose (n + l) (hindex l hl) z hz)
    (fun q hq => hP _ (htarget hq))
  have hcurrent : S.coordinateAt n a ∈ K.currentSet S n := ⟨a, ha, rfl⟩
  obtain ⟨z, hzW, hzP, hdist⟩ := Hf.2 _ hcurrent
  exact ⟨z, fun l hl => Hf.1 l hl hzW, hzP, hdist⟩

/-- One pair of positive tolerances works for all rows at this finite level. -/
structure PreimageObservation {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K : InvariantCompacts Φ) (T : FiniteTriangle Φ j) (S : TriangleState T) where
  targetTolerance : ℝ
  target_pos : 0 < targetTolerance
  mapTolerance : ℝ
  map_pos : 0 < mapTolerance
  property : ∀ n : Fin j, RowPreimageProperty K T S n targetTolerance mapTolerance

theorem exists_preimageObservation {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K : InvariantCompacts Φ) (T : FiniteTriangle Φ j) (S : TriangleState T) :
    Nonempty (PreimageObservation K T S) := by
  classical
  choose δ hδ ρ hρ H using (fun n : Fin j => exists_row_preimage_observation K T S n)
  obtain ⟨d, hd, Hd⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : Fin j => (0 : ℝ)) (y := δ) hδ
  obtain ⟨r, hr, Hr⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : Fin j => (0 : ℝ)) (y := ρ) hρ
  refine ⟨⟨d, hd, r, hr, ?_⟩⟩
  intro n
  apply (H n).mono
  · have Hdn : d < δ n := by simpa only [zero_add] using Hd n
    exact Hdn.le
  · have Hrn : r < ρ n := by simpa only [zero_add] using Hr n
    exact Hrn.le

/-- A single pair of observation tolerances works for two invariant compact
sequences whose sets agree at precisely the finite indices used at stage `j`.
The selected conjugacy state and finite triangle are held fixed. -/
theorem exists_common_preimageObservation_of_prefix_eq
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K L : InvariantCompacts Φ) (T : FiniteTriangle Φ j)
    (S : TriangleState T)
    (hstart : ∀ n : Fin j, K.compactSet n = L.compactSet n)
    (hterminal : K.compactSet j = L.compactSet j) :
    ∃ δ > 0, ∃ ρ > 0,
      (∀ n : Fin j, RowPreimageProperty K T S n δ ρ) ∧
      (∀ n : Fin j, RowPreimageProperty L T S n δ ρ) := by
  obtain ⟨O⟩ := exists_preimageObservation K T S
  refine ⟨O.targetTolerance, O.target_pos,
    O.mapTolerance, O.map_pos, O.property, ?_⟩
  intro n
  exact (RowPreimageProperty.congr_invariant_compacts n
    O.targetTolerance O.mapTolerance (hstart n) hterminal).mp (O.property n)

/-- The observation is chosen from this finite state only. -/
noncomputable def preimageObservation {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (K : InvariantCompacts Φ) (T : FiniteTriangle Φ j) (S : TriangleState T) :
    PreimageObservation K T S := Classical.choice (exists_preimageObservation K T S)

/-- Choose the target tolerance from only the sets `K₀, …, Kⱼ` at one
fixed finite triangle and conjugacy state. Unrealised prefixes receive the
positive default `1`. -/
noncomputable def prefixPreimageTargetTolerance
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ) : ℝ := by
  classical
  exact if hp : ∃ K : InvariantCompacts Φ,
      ∀ i : Fin (j + 1), K.compactSet i = p i then
    (preimageObservation (Classical.choose hp) T S).targetTolerance
  else 1

/-- Choose the companion map-error tolerance from the same finite compact
prefix and finite state. -/
noncomputable def prefixPreimageMapTolerance
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ) : ℝ := by
  classical
  exact if hp : ∃ K : InvariantCompacts Φ,
      ∀ i : Fin (j + 1), K.compactSet i = p i then
    (preimageObservation (Classical.choose hp) T S).mapTolerance
  else 1

theorem prefixPreimageTargetTolerance_pos
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ) :
    0 < prefixPreimageTargetTolerance T S p := by
  classical
  unfold prefixPreimageTargetTolerance
  split_ifs with hp
  · exact (preimageObservation (Classical.choose hp) T S).target_pos
  · exact zero_lt_one

theorem prefixPreimageMapTolerance_pos
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ) :
    0 < prefixPreimageMapTolerance T S p := by
  classical
  unfold prefixPreimageMapTolerance
  split_ifs with hp
  · exact (preimageObservation (Classical.choose hp) T S).map_pos
  · exact zero_lt_one

/-- Every invariant compact sequence with the selected finite prefix has
the same positive target tolerance available; the map-error tolerance may
be chosen afterward. This is the `K`-dependence part of Proposition 4.6
once the finite conjugacy state is fixed. -/
theorem prefixPreimageTargetTolerance_property
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ)
    (K : InvariantCompacts Φ)
    (hK : ∀ i : Fin (j + 1), K.compactSet i = p i) :
    ∃ ρ > 0, ∀ n : Fin j,
      RowPreimageProperty K T S n
        (prefixPreimageTargetTolerance T S p) ρ := by
  classical
  have hp : ∃ K' : InvariantCompacts Φ,
      ∀ i : Fin (j + 1), K'.compactSet i = p i := ⟨K, hK⟩
  let L : InvariantCompacts Φ := Classical.choose hp
  let O : PreimageObservation L T S := preimageObservation L T S
  have hL : ∀ i : Fin (j + 1), L.compactSet i = p i :=
    Classical.choose_spec hp
  have htarget : prefixPreimageTargetTolerance T S p = O.targetTolerance := by
    simp only [prefixPreimageTargetTolerance, dite_eq_left hp, O, L]
  refine ⟨O.mapTolerance, O.map_pos, ?_⟩
  intro n
  rw [htarget]
  have hstart : L.compactSet n = K.compactSet n :=
    (hL n.castSucc).trans (hK n.castSucc).symm
  have hterminal : L.compactSet j = K.compactSet j := by
    simpa only [Fin.val_last] using
      (hL (Fin.last j)).trans (hK (Fin.last j)).symm
  exact (RowPreimageProperty.congr_invariant_compacts n
    O.targetTolerance O.mapTolerance hstart hterminal).mp (O.property n)

/-- Both tolerances selected from a finite compact prefix work for every
invariant sequence with that prefix at the fixed triangle and conjugacy. -/
theorem prefixPreimageTolerances_property
    {Φ : MarkedHolomorphicSystem} {j : ℕ}
    (T : FiniteTriangle Φ j) (S : TriangleState T)
    (p : Fin (j + 1) → Set ℂ)
    (K : InvariantCompacts Φ)
    (hK : ∀ i : Fin (j + 1), K.compactSet i = p i) :
    ∀ n : Fin j,
      RowPreimageProperty K T S n
        (prefixPreimageTargetTolerance T S p)
        (prefixPreimageMapTolerance T S p) := by
  classical
  have hp : ∃ K' : InvariantCompacts Φ,
      ∀ i : Fin (j + 1), K'.compactSet i = p i := ⟨K, hK⟩
  let L : InvariantCompacts Φ := Classical.choose hp
  let O : PreimageObservation L T S := preimageObservation L T S
  have hL : ∀ i : Fin (j + 1), L.compactSet i = p i :=
    Classical.choose_spec hp
  have htarget : prefixPreimageTargetTolerance T S p = O.targetTolerance := by
    simp only [prefixPreimageTargetTolerance, dite_eq_left hp, O, L]
  have hmap : prefixPreimageMapTolerance T S p = O.mapTolerance := by
    simp only [prefixPreimageMapTolerance, dite_eq_left hp, O, L]
  intro n
  rw [htarget, hmap]
  have hstart : L.compactSet n = K.compactSet n :=
    (hL n.castSucc).trans (hK n.castSucc).symm
  have hterminal : L.compactSet j = K.compactSet j := by
    simpa only [Fin.val_last] using
      (hL (Fin.last j)).trans (hK (Fin.last j)).symm
  exact (RowPreimageProperty.congr_invariant_compacts n
    O.targetTolerance O.mapTolerance hstart hterminal).mp (O.property n)

end WanderingDynamics
