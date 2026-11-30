module
public import MCWDClassification.EssentialThinRadiusCriterion
public import MCWDClassification.PositiveRadiusDiscreteLimit

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- An eventually nonincreasing radius sequence that does not vanish has
a positive eventual lower bound. -/
theorem positive_lower_bound_of_antitone_tail
    (r : ℕ → ℝ≥0∞) (N : ℕ)
    (hdec : ∀ m ≥ N, ∀ n ≥ m, r n ≤ r m)
    (hn : ¬ Tendsto r atTop (𝓝 0)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop, c ≤ r n := by
  have ha : Antitone (fun n => r (n + N)) := by
    intro i j hij
    exact hdec (i + N) (Nat.le_add_left N i) (j + N) (Nat.add_le_add_right hij N)
  have hn' : ¬ Tendsto (fun n => r (n + N)) atTop (𝓝 0) :=
    fun h => hn ((tendsto_add_atTop_iff_nat N).1 h)
  rw [ENNReal.tendsto_atTop_zero_iff_lt_of_antitone ha] at hn'
  push Not at hn'
  obtain ⟨c, hc, hb⟩ := hn'
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hnN
  simpa only [Nat.sub_add_cancel hnN] using hb (n - N)

namespace PreferredDiscLift
/-- Essential thickness supplies the positive lower bound used at
original line 786, by the already proved radius dichotomy. -/
theorem essentiallyThick_radius_lower_bound
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (hthick : F.EssentiallyThick) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop, c ≤ F.orbitInjectivityRadius n z := by
  have hn : ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) :=
    fun h => hthick ((L.essentiallyThin_iff_radius_tendsto_zero hs).2 h)
  rcases L.orbit_radius_dichotomy hs with ht | ⟨N, _, hdec⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    exact (ht.eventually (lt_mem_nhds (by simp : (1 : ℝ≥0∞) < ⊤))).mono
      (fun _ h => h.le)
  · exact positive_lower_bound_of_antitone_tail _ N hdec hn

/-- The essentially thick case of Lemma 4.3 has a discrete limit group,
following the identity-isolation argument at original line 786. -/
theorem limit_discrete_of_essentiallyThick
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) (hthick : F.EssentiallyThick)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    DiscreteTopology Γ := by
  obtain ⟨c, hc, hr⟩ := L.essentiallyThick_radius_lower_bound hs hthick
  exact L.limit_discrete_of_radius_lower_bound Γ hg c hc hr

end PreferredDiscLift
end MCWDClassification
