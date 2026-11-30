module
public import MCWDClassification.InfinitesimalBasepoint
public import MCWDClassification.PreferredRadiusDichotomy
public import MCWDClassification.Sections.Section03RadiusPropagation

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- An eventually nonincreasing nonnegative sequence with a subsequence
tending to zero tends to zero along the full sequence. -/
theorem radius_tendsto_zero_of_antitone_tail
    (r : ℕ → ℝ≥0∞) (N : ℕ)
    (hdec : ∀ m ≥ N, ∀ n ≥ m, r n ≤ r m)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (ht : Tendsto (fun j => r (s j)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact False.elim ((not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ a)) ha)
  · intro b hb
    have hsmall := ht.eventually (gt_mem_nhds hb)
    obtain ⟨j, hj, hjN⟩ :=
      (hsmall.and (hs.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
    filter_upwards [eventually_ge_atTop (s j)] with n hn
    exact (hdec (s j) hjN n hn).trans_lt hj

namespace PreferredDiscLift
/-- The essential-thinness criterion at original line 784 follows from
Proposition 3.4 and the radius dichotomy: its zero subsequence cannot
occur in the infinite-radius branch and forces a decreasing tail to zero. -/
theorem essentiallyThin_iff_radius_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hdef : Summable (fun i => 1 - F.distortion i z)) :
    F.EssentiallyThin ↔ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  constructor
  · rintro ⟨w, s, hs, hw⟩
    have hz : Tendsto (fun j => F.orbitInjectivityRadius (s j) z) atTop (𝓝 0) :=
      proposition_3_4 F w s hw z
    rcases L.orbit_radius_dichotomy hdef with htop | ⟨N, _, hdec⟩
    · exact False.elim (ENNReal.zero_ne_top (tendsto_nhds_unique hz (htop.comp hs.tendsto_atTop)))
    · exact radius_tendsto_zero_of_antitone_tail _ N hdec s hs hz
  · intro hz
    exact ⟨z, id, strictMono_id, hz⟩

end PreferredDiscLift
namespace HyperbolicSystem

/-- In the noncontracting cases of the author-adjusted Theorem 6.1,
essential thinness forces the injectivity radii along every orbit to zero.
This is the radius conclusion supplied by Lemma 4.3, with no connectivity claim. -/
theorem radius_tendsto_zero_of_thin_noncontracting (F : HyperbolicSystem)
    (hthin : F.EssentiallyThin) (hF : ¬ F.InfinitesimallyContracting)
    (z : F.U 0) :
    Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  have hs : Summable (fun n => 1 - F.distortion n z) := by
    by_contra hn
    apply hF
    apply (F.infinitesimallyContracting_iff_at z).mpr
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mp hn
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  exact (P.essentiallyThin_iff_radius_tendsto_zero hs).mp hthin

end HyperbolicSystem
end MCWDClassification
