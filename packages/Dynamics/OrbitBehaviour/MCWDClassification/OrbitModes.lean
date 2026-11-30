module
public import MCWDClassification.OrbitBehaviour
public import MCWDClassification.CoverDistanceSeparation

/-! # Distance modes for hyperbolic systems

Source: source/MCWD.pdf. These are the same three positive-distance
occurrence conditions used for plane wandering domains in the introduction.
-/
@[expose] public section
open Filter
open scoped Topology
namespace MCWDClassification.HyperbolicSystem

/-- Both nontrivial contraction and strict positive-limit convergence occur,
and no pair has a positive eventually constant orbit distance. -/
def Bimodal (F : HyperbolicSystem) : Prop :=
  (∃ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < F.orbitDistance n z w)) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n z w) ∧
  (∀ z w : F.U 0, ¬ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, F.orbitDistance n z w = c)

/-- All three positive-distance modes occur. Exhaustiveness is a theorem,
not an additional conjunct in the definition. -/
def Trimodal (F : HyperbolicSystem) : Prop :=
  (∃ z w : F.U 0, Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < F.orbitDistance n z w)) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n z w) ∧
  (∃ z w : F.U 0, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, F.orbitDistance n z w = c)

/-- Strictly positive orbit distances follow from never coalescing. -/
theorem positive_orbit_distance (F : HyperbolicSystem) (z w : F.U 0)
    (hne : ¬ F.EventuallyCoincident z w) (n : ℕ) :
    0 < F.orbitDistance n z w :=
  MCWDClassification.coverDistance_pos_of_ne (F.discCover n)
    (fun h => hne ⟨n, h⟩)

/-- Package the already proved two-mode alternatives into the public bimodal
definition. Exhaustiveness is a proved input here, not part of that definition. -/
theorem bimodal_of_two_mode_alternatives (F : HyperbolicSystem)
    (hall : ∀ z w : F.U 0, ¬ F.EventuallyCoincident z w →
      Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ∨
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n z w)
    (hzero : ∃ z w : F.U 0, ¬ F.EventuallyCoincident z w ∧
      Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0))
    (hsemi : ∃ z w : F.U 0, ¬ F.EventuallyCoincident z w ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n z w) : F.Bimodal := by
  obtain ⟨z, w, hne, hz⟩ := hzero
  obtain ⟨a, b, _, c, hc, ht, hs⟩ := hsemi
  refine ⟨⟨z, w, hz, F.positive_orbit_distance z w hne⟩,
    ⟨a, b, c, hc, ht, hs⟩, ?_⟩
  rintro x y ⟨d, hd, he⟩
  have hne : ¬ F.EventuallyCoincident x y := by
    intro h
    obtain ⟨n, hn0, hnd⟩ := (h.eventually_distance_zero.and he).exists
    exact (ne_of_gt hd) (hnd.symm.trans hn0)
  have hdt : Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 d) :=
    (tendsto_congr' he).mpr tendsto_const_nhds
  rcases hall x y hne with hz | ⟨c, _, hct, hstrict⟩
  · exact (ne_of_gt hd) (tendsto_nhds_unique hdt hz)
  · have hcd : c = d := tendsto_nhds_unique hct hdt
    obtain ⟨n, hn⟩ := he.exists
    have hlt := hstrict n
    rw [hn, hcd] at hlt
    exact (lt_irrefl d) hlt

/-- Package the three already proved occurrence witnesses. A separate
noncoincidence premise is needed only to derive positivity in the zero-limit mode. -/
theorem trimodal_of_occurrences (F : HyperbolicSystem)
    (hzero : ∃ z w : F.U 0, ¬ F.EventuallyCoincident z w ∧
      Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0))
    (hsemi : ∃ z w : F.U 0, ¬ F.EventuallyCoincident z w ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 c) ∧
        ∀ n, c < F.orbitDistance n z w)
    (hiso : ∃ z w : F.U 0, ¬ F.EventuallyCoincident z w ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n z w = c) : F.Trimodal := by
  obtain ⟨z, w, hne, hz⟩ := hzero
  obtain ⟨a, b, _, c, hc, ht, hs⟩ := hsemi
  obtain ⟨x, y, _, d, hd, he⟩ := hiso
  exact ⟨⟨z, w, hz, F.positive_orbit_distance z w hne⟩,
    ⟨a, b, c, hc, ht, hs⟩, ⟨x, y, d, hd, he⟩⟩

end MCWDClassification.HyperbolicSystem
