module
public import MCWDClassification.Dynamics
public import MCWDClassification.InjectivityRadius

@[expose] public section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The exceptional pairs E in Theorem A, extended to systems at line 339. -/
def EventuallyCoincident (F : HyperbolicSystem) (z w : F.U 0) : Prop :=
  ∃ n : ℕ, F.orbit z n = F.orbit w n

/-- Global contraction, as named at line 190 from Theorem A(i). -/
def GloballyContracting (F : HyperbolicSystem) : Prop :=
  ∀ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0)

/-- Global semi-contraction excludes all eventually coincident pairs. -/
def GloballySemiContracting (F : HyperbolicSystem) : Prop :=
  ∀ z w : F.U 0, ¬ F.EventuallyCoincident z w →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n : ℕ, F.orbitDistance n z w ≠ c

/-- Global eventual isometry has one time threshold for every pair, as in A(iii). -/
def GloballyEventuallyIsometric (F : HyperbolicSystem) : Prop :=
  ∃ N : ℕ, ∀ z w : F.U 0, ¬ F.EventuallyCoincident z w →
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, F.orbitDistance n z w = c

/-- Local eventual isometry, source lines 218–220: the threshold may depend
 on a compact subset, but is uniform over all noncoincident pairs in it. -/
def LocallyEventuallyIsometric (F : HyperbolicSystem) : Prop :=
  ∀ K : Set (F.U 0), IsCompact K → ∃ N : ℕ,
    ∀ z ∈ K, ∀ w ∈ K, ¬ F.EventuallyCoincident z w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, F.orbitDistance n z w = c

/-- The extended-real injectivity-radius sequence δ_n from Definition 1.3.
 The value infinity is retained for simply connected surfaces. -/
def orbitInjectivityRadius (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) : ℝ≥0∞ :=
  injectivityRadius (F.discCover n) (F.orbit z n)

/-- Definition 1.3 in the system setting explicitly authorized at line 339. -/
def EssentiallyThin (F : HyperbolicSystem) : Prop :=
  ∃ z : F.U 0, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n => F.orbitInjectivityRadius (k n) z) atTop (𝓝 0)

def EssentiallyThick (F : HyperbolicSystem) : Prop := ¬ F.EssentiallyThin

/-- Coinciding orbits remain equal at every later time. -/
theorem orbit_eq_of_le (F : HyperbolicSystem) {z w : F.U 0} {k n : ℕ}
    (h : F.orbit z k = F.orbit w k) (hkn : k ≤ n) :
    F.orbit z n = F.orbit w n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction m with
  | zero => exact h
  | succ m ih => exact congrArg (F.map (k + m)) ih

/-- The exceptional pair condition is an equivalence relation. -/
theorem eventuallyCoincident_equivalence (F : HyperbolicSystem) :
    Equivalence F.EventuallyCoincident := by
  refine ⟨fun z => ⟨0, rfl⟩, ?_, ?_⟩
  · rintro z w ⟨n, h⟩
    exact ⟨n, h.symm⟩
  · rintro z w v ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, (F.orbit_eq_of_le hn (le_max_left n m)).trans
      (F.orbit_eq_of_le hm (le_max_right n m))⟩

/-- Eventually coincident pairs have eventually zero hyperbolic distance. -/
theorem EventuallyCoincident.eventually_distance_zero {F : HyperbolicSystem}
    {z w : F.U 0} (h : F.EventuallyCoincident z w) :
    ∀ᶠ n : ℕ in atTop, F.orbitDistance n z w = 0 := by
  obtain ⟨k, hk⟩ := h
  refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
  unfold orbitDistance
  rw [F.orbit_eq_of_le hk hn]
  exact coverDistance_self _ _

end MCWDClassification.HyperbolicSystem
