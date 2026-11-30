module
public import MCWDClassification.ShiftedSystems
public import MCWDClassification.EssentialThinRadiusCriterion
public import MCWDClassification.InjectivityCoverIndependence

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Removing finitely many initial maps preserves infinitesimal
non-contraction, by summability of the distortion defects. -/
theorem shift_not_infinitesimallyContracting (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (k : ℕ) :
    ¬ (F.shift k).InfinitesimallyContracting := by
  let z : F.U 0 := Classical.choice inferInstance
  have hs : Summable (fun n => 1 - F.distortion n z) := by
    by_contra hn
    apply hF
    apply (F.infinitesimallyContracting_iff_at z).mpr
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mp hn
  have htail : Summable (fun n => 1 - (F.shift k).distortion n (F.orbit z k)) := by
    simp only [shift_distortion]
    simpa only [Nat.add_comm] using (summable_nat_add_iff k).mpr hs
  intro hc
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => (F.shift k).distortion_defect_nonneg n (F.orbit z k))).mpr
      (hc (F.orbit z k))) htail

/-- The injectivity radius is unchanged when the same orbit is viewed
from a later starting time, independently of the chosen disc covers. -/
theorem shift_orbitInjectivityRadius (F : HyperbolicSystem) (k n : ℕ) (z : F.U 0) :
    (F.shift k).orbitInjectivityRadius n (F.orbit z k) = F.orbitInjectivityRadius (k + n) z := by
  unfold orbitInjectivityRadius
  rw [shift_orbit]
  exact injectivityRadius_independent _ _ _

/-- Essential thinness is retained on every tail of a noncontracting
system. This allows the compact-leaf construction to start at any U_k. -/
theorem shift_essentiallyThin_of_noncontracting (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) (k : ℕ) :
    (F.shift k).EssentiallyThin := by
  let z : F.U 0 := Classical.choice inferInstance
  have ht := F.radius_tendsto_zero_of_thin_noncontracting hthin hF z
  refine ⟨F.orbit z k, id, strictMono_id, ?_⟩
  simpa only [id_eq, shift_orbitInjectivityRadius, comp_def] using
    ht.comp (show Tendsto (fun n : ℕ => k + n) atTop atTop from
      (show StrictMono (fun n : ℕ => k + n) from fun i j hij => Nat.add_lt_add_left hij k).tendsto_atTop)

end MCWDClassification.HyperbolicSystem
