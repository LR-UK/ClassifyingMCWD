module
public import MCWDClassification.Sections.Section03Distortion

@[expose] public section
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The uniform defect bound makes the equality case simultaneous at every point. -/
theorem distortion_eq_one_iff (F : HyperbolicSystem) (z w : F.U 0) (n : ℕ) :
    F.distortion n z = 1 ↔ F.distortion n w = 1 := by
  have step (a b : F.U 0) (ha : F.distortion n a = 1) : F.distortion n b = 1 := by
    have h := (orbit_distortion_defect_bounds F b a n).2
    rw [ha, sub_self, mul_zero] at h
    have hle := F.distortion_le_one n b
    linarith
  exact ⟨step z w, step w z⟩

/-- Strict distortion is also independent of the initial point at each time. -/
theorem distortion_lt_one_iff (F : HyperbolicSystem) (z w : F.U 0) (n : ℕ) :
    F.distortion n z < 1 ↔ F.distortion n w < 1 := by
  have step (a b : F.U 0) (ha : F.distortion n a < 1) : F.distortion n b < 1 := by
    by_contra hb
    have hb1 : F.distortion n b = 1 := le_antisymm (F.distortion_le_one n b) (le_of_not_gt hb)
    have ha1 := (F.distortion_eq_one_iff a b n).mpr hb1
    linarith
  exact ⟨step z w, step w z⟩

/-- Proposition 3.3 reduces infinitesimal contraction to one base point. -/
theorem infinitesimallyContracting_iff_at (F : HyperbolicSystem) (z : F.U 0) :
    F.InfinitesimallyContracting ↔
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - F.distortion n z)) atTop atTop := by
  constructor
  · exact fun h => h z
  · intro h w
    exact (proposition_3_3 F w z).2.2.1.mpr h

/-- The summability and infinitely-many-strict-terms clauses both transfer. -/
theorem infinitesimallySemiContracting_iff_at (F : HyperbolicSystem) (z : F.U 0) :
    F.InfinitesimallySemiContracting ↔
      Summable (fun n => 1 - F.distortion n z) ∧ Set.Infinite {n | F.distortion n z < 1} := by
  constructor
  · exact fun h => h z
  · rintro ⟨hs, hi⟩ w
    refine ⟨(proposition_3_3 F w z).2.1.mpr hs, ?_⟩
    have he : {n | F.distortion n w < 1} = {n | F.distortion n z < 1} :=
      Set.ext (fun n => F.distortion_lt_one_iff w z n)
    rw [he]
    exact hi

/-- One point supplies the same eventual-isometry threshold for all points. -/
theorem infinitesimallyEventuallyIsometric_iff_at (F : HyperbolicSystem) (z : F.U 0) :
    F.InfinitesimallyEventuallyIsometric ↔ ∃ N : ℕ, ∀ n ≥ N, F.distortion n z = 1 := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => hN n hn z⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn w => (F.distortion_eq_one_iff z w n).mp (hN n hn)⟩

end MCWDClassification.HyperbolicSystem
