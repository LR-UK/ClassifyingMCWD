module
public import MCWDClassification.OrbitDistanceLimits
public import MCWDClassification.MinimisingLifts
public import MCWDClassification.GeometryCompatibility

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.HyperbolicSystem

/-- Every orbit distance bounds its decreasing limit from above. -/
theorem orbitDistanceLimit_le (F : HyperbolicSystem) (x y : F.U 0) (n : ℕ) :
    F.orbitDistanceLimit x y ≤ F.orbitDistance n x y := by
  have hanti : Antitone (fun n => F.orbitDistance n x y) := antitone_nat_of_succ_le (fun k => F.orbitDistance_succ_le k x y)
  apply le_of_tendsto (F.orbitDistance_tendsto_limit x y)
  exact eventually_atTop.mpr ⟨n, fun k hk => hanti hk⟩

/-- A decreasing orbit-distance sequence is eventually equal to its limit
exactly when it attains that limit at a finite time. -/
theorem eventually_distance_eq_limit_iff_attained (F : HyperbolicSystem) (x y : F.U 0) :
    (∀ᶠ n in atTop, F.orbitDistance n x y = F.orbitDistanceLimit x y) ↔
      ∃ n, F.orbitDistance n x y = F.orbitDistanceLimit x y := by
  constructor
  · exact fun h => h.exists
  · rintro ⟨n, hn⟩
    have hanti : Antitone (fun n => F.orbitDistance n x y) := antitone_nat_of_succ_le (fun k => F.orbitDistance_succ_le k x y)
    apply eventually_atTop.mpr
    refine ⟨n, fun k hk => le_antisymm ?_ (F.orbitDistanceLimit_le x y k)⟩
    exact (hanti hk).trans_eq hn

/-- Eventual constancy can always be expressed with the canonical distance
limit, rather than a separately chosen constant. -/
theorem eventually_constant_distance_iff_eq_limit (F : HyperbolicSystem) (x y : F.U 0) :
    (∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∀ᶠ n in atTop, F.orbitDistance n x y = F.orbitDistanceLimit x y := by
  constructor
  · rintro ⟨c, hc⟩
    have hce : (fun n => F.orbitDistance n x y) =ᶠ[atTop] (fun _ => c) := hc
    have ht : Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) :=
      tendsto_const_nhds.congr' hce.symm
    have he := tendsto_nhds_unique (F.orbitDistance_tendsto_limit x y) ht
    simpa only [he] using hc
  · exact fun h => ⟨F.orbitDistanceLimit x y, h⟩

/-- The metric attainment step in the eventually-isometric clause:
eventual constancy is equivalent to a finite-time pair of covering lifts
realising the limiting distance. The first lift is fixed arbitrarily. -/
theorem eventually_constant_distance_iff_lift_attains_limit
    (F : HyperbolicSystem) (x y : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (a : ℕ → unitDisc) (ha : ∀ n, (p n).projection (a n) = F.orbit x n) :
    (∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∃ n, ∃ b : unitDisc, (p n).projection b = F.orbit y n ∧
        RiemannDynamics.hyperbolicDistDisk (a n : ℂ) (b : ℂ) = F.orbitDistanceLimit x y := by
  rw [F.eventually_constant_distance_iff_eq_limit x y,
    F.eventually_distance_eq_limit_iff_attained x y]
  have hdist (n : ℕ) : F.orbitDistance n x y =
      coverDistance (p n) ((p n).projection (a n)) (F.orbit y n) := by
    rw [ha n]
    exact coverDistance_independent (F.discCover n) (p n) _ _
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨b, hb, hd⟩ := exists_minimising_lift (p n) (a n) (F.orbit y n)
    refine ⟨n, b, hb, ?_⟩
    rw [← hd, ← hdist n, hn]
  · rintro ⟨n, b, hb, hd⟩
    refine ⟨n, le_antisymm ?_ (F.orbitDistanceLimit_le x y n)⟩
    rw [hdist n, ← hb, ← hd]
    exact coverDistance_le (p n) (a n) b

end MCWDClassification.HyperbolicSystem

