module
public import MCWDClassification.BlaschkeModelInfiniteHoles
public import MCWDClassification.StageDeletedDomains
public import MCWDClassification.BlaschkeModelRegularCovering

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Retained actual infinite construction data, so the domain, covering
and later realisation arguments use the same choices of holes and maps. -/
structure ModelInfiniteHoleData where
  parameter : ℕ → ℝ
  radius : ℕ → ℝ
  holes : ℕ → ℕ → FiniteDiscHoleFamily
  parameter_mem : ∀ n, parameter n ∈ Ioo 0 1
  parameter_strict : StrictMono parameter
  parameter_limit : Tendsto parameter atTop (𝓝 1)
  radius_mem : ∀ n, radius n ∈ Ioo 0 1
  radius_initial : radius 0 = 1 / 2
  radius_strict : StrictMono radius
  radius_limit : Tendsto radius atTop (𝓝 1)
  injective : ∀ n, InjOn (modelBlaschkeEval (parameter n)) (closedBall (0 : ℂ) (radius n))
  preimage : ∀ k m, k ≤ m → (holes k m).support = ball (0 : ℂ) 1 ∩
    (modelBlaschkeEval (parameter k)) ⁻¹' (holes (k + 1) m).support
  holes_mono : ∀ k m l, k ≤ m + 1 → m ≤ l → (holes k m).holes ⊆ (holes k l).holes
  critical : ∀ k m, k ≤ m → (modelBlaschkeCritical (parameter k) : ℂ) ∈ (holes k m).support
  zero : ∀ k m, k ≤ m + 1 → (0 : ℂ) ∉ (holes k m).support
  new_holes_outside : ∀ k m, k ≤ m + 1 →
    Disjoint ((holes k (m + 1)).support \ (holes k m).support) (ball (0 : ℂ) (radius (m + 1)))
  new_critical : ∀ m, 0 < m → (modelBlaschkeCritical (parameter m) : ℂ) ∉ (holes m (m - 1)).support

namespace ModelInfiniteHoleData

/-- The data exist by the source's compatible finite-stage construction. -/
theorem nonempty : Nonempty ModelInfiniteHoleData := by
  obtain ⟨a, r, F, ha, has, hal, hr, hr0, hrs, hrl, hi, hpre, hmono, hc, h0, hout, hnewc⟩ :=
    exists_model_infinite_holes
  exact ⟨⟨a, r, F, ha, has, hal, hr, hr0, hrs, hrl, hi, hpre, hmono, hc, h0, hout, hnewc⟩⟩

/-- The actual sets U_n from the final paragraph of Proposition 7.1. -/
def domain (D : ModelInfiniteHoleData) (n : ℕ) : Set ℂ :=
  stageDeletedDomain (fun k m => (D.holes k m).support) n

theorem domain_subset_disc (D : ModelInfiniteHoleData) (n : ℕ) :
    D.domain n ⊆ ball (0 : ℂ) 1 := fun _ hz => hz.1

theorem isOpen_domain (D : ModelInfiniteHoleData) (n : ℕ) : IsOpen (D.domain n) := by
  apply isOpen_stageDeletedDomain (fun k m => (D.holes k m).support) D.radius
    (fun k m l hkm hml => FiniteDiscHoleFamily.support_mono (D.holes_mono k m l (by omega) hml))
    D.radius_strict.monotone (fun m => (D.radius_mem m).2) D.radius_limit
    (fun k m _ => (D.holes k m).isCompact_support.isClosed)
  intro k m hkm
  exact D.new_holes_outside k m (by omega)

theorem zero_mem_domain (D : ModelInfiniteHoleData) (n : ℕ) : (0 : ℂ) ∈ D.domain n :=
  zero_mem_stageDeletedDomain _ (fun k m hkm => D.zero k m (by omega)) n

theorem critical_notMem_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    (modelBlaschkeCritical (D.parameter n) : ℂ) ∉ D.domain n :=
  marked_point_notMem_stageDeletedDomain (fun k m => (D.holes k m).support)
    (fun k => (modelBlaschkeCritical (D.parameter k) : ℂ))
    (fun k => D.critical k k le_rfl) n

theorem domain_preimage (D : ModelInfiniteHoleData) (n : ℕ) :
    ball (0 : ℂ) 1 ∩ (modelBlaschkeEval (D.parameter n)) ⁻¹' D.domain (n + 1) =
      D.domain n := by
  apply stageDeletedDomain_preimage (fun k m => (D.holes k m).support)
    (fun k => modelBlaschkeEval (D.parameter k))
    (fun k m l hkm hml => FiniteDiscHoleFamily.support_mono (D.holes_mono k m l (by omega) hml))
  · intro k
    have haa : |D.parameter k| < 1 := by
      simpa only [abs_of_pos (D.parameter_mem k).1] using (D.parameter_mem k).2
    exact modelBlaschkeEval_mapsTo_disc haa
  · intro k m hkm _z hzD
    have h := D.preimage k m (by omega)
    constructor
    · intro hz
      exact h.symm.subset ⟨hzD, hz⟩
    · intro hz
      exact (h.subset hz).2

theorem mapsTo_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    MapsTo (modelBlaschkeEval (D.parameter n)) (D.domain n) (D.domain (n + 1)) :=
  fun _z hz => ((D.domain_preimage n).symm.subset hz).2

def domainMap (D : ModelInfiniteHoleData) (n : ℕ) : D.domain n → D.domain (n + 1) :=
  fun z => ⟨modelBlaschkeEval (D.parameter n) z, D.mapsTo_domain n z.property⟩

theorem analyticOnNhd_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    AnalyticOnNhd ℂ (modelBlaschkeEval (D.parameter n)) (D.domain n) := by
  have haa : |D.parameter n| < 1 := by
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  exact (modelBlaschkeEval_analyticOnNhd haa).mono
    ((D.domain_subset_disc n).trans ball_subset_closedBall)

theorem deriv_ne_zero_on_domain (D : ModelInfiniteHoleData) (n : ℕ)
    {z : ℂ} (hz : z ∈ D.domain n) : deriv (modelBlaschkeEval (D.parameter n)) z ≠ 0 := by
  apply (modelBlaschkeEval_deriv_ne_zero_iff (D.parameter_mem n).1 (D.parameter_mem n).2
    (mem_ball_zero_iff.mp (D.domain_subset_disc n hz)).le).mpr
  intro h
  exact D.critical_notMem_domain n (h ▸ hz)

theorem critical_value_notMem_next_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    modelBlaschkeEval (D.parameter n) (modelBlaschkeCritical (D.parameter n) : ℂ) ∉
      D.domain (n + 1) := by
  intro hv
  have hcD : (modelBlaschkeCritical (D.parameter n) : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (modelBlaschkeCritical_norm_lt_one
      (D.parameter_mem n).1 (D.parameter_mem n).2)
  exact D.critical_notMem_domain n ((D.domain_preimage n).subset ⟨hcD, hv⟩)

/-- The covering restriction is already regular on the actual next domain.
Connectedness of those domains remains a separate topological obligation. -/
theorem coveringOn_next_domain (D : ModelInfiniteHoleData) (n : ℕ) :
    let haa : |D.parameter n| < 1 := by
      simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
    IsCoveringMapOn (modelBlaschke (D.parameter n) haa).discMap
      {y : ball (0 : ℂ) 1 | (y : ℂ) ∈ D.domain (n + 1)} := by
  dsimp only
  apply (modelBlaschke_disc_coveringOn_regular_values
    (D.parameter_mem n).1 (D.parameter_mem n).2).mono
  intro y hy
  change (y : ℂ) ≠ modelBlaschkeEval (D.parameter n) (modelBlaschkeCritical (D.parameter n) : ℂ)
  intro h
  exact D.critical_value_notMem_next_domain n (h ▸ hy)

end ModelInfiniteHoleData
end MCWDClassification
