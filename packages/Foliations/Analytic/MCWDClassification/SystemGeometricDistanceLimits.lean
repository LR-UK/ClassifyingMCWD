module
public import MCWDClassification.DiscGeometricDistanceLimits
public import MCWDClassification.Dynamics

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification

/-- The distance limit in Theorem 4.6 follows from convergence of the
chosen first lifts and geometric convergence of the second covering fibres.
Closedness, nonemptiness and monotonicity are derived from the actual
coverings and Schwarz--Pick, rather than supplied as extra assumptions. -/
theorem tendsto_orbitDistance_of_geometric_fibres
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x : ℕ → unitDisc) (a : unitDisc)
    (hproj : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hx : Tendsto x atTop (𝓝 a))
    (T : Set unitDisc) (hT : T.Nonempty)
    (hgeo : GeometricallyConverges
      (fun n => {b | (p n).projection b = F.orbit w n}) T) :
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 (discInfDist a T)) := by
  let S : ℕ → Set unitDisc := fun n => {b | (p n).projection b = F.orbit w n}
  have heq (n : ℕ) : F.orbitDistance n z w = discInfDist (x n) (S n) := by
    calc
      F.orbitDistance n z w = coverDistance (p n) (F.orbit z n) (F.orbit w n) :=
        coverDistance_independent (F.discCover n) (p n) _ _
      _ = discInfDist (x n) (S n) := by
        rw [← hproj n]
        exact coverDistance_eq_discInfDist_fibre (p n) (x n) (F.orbit w n)
  have hclosed (n : ℕ) : IsClosed (S n) :=
    isClosed_singleton.preimage (p n).holomorphic.continuous
  have hne (n : ℕ) : (S n).Nonempty := (p n).surjective (F.orbit w n)
  have hanti : Antitone (fun n => discInfDist (x n) (S n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← heq, ← heq]
    exact F.orbitDistance_succ_le n z w
  have ht := tendsto_discInfDist_of_geometric_limit S T hclosed hne hT hgeo x a hx hanti
  simpa only [← heq] using ht

/-- For a closed limiting orbit, contraction is equivalent to the limit
lift lying on that orbit. The geometric-fibre convergence remains the
preceding proof obligation from the manuscript. -/
theorem orbitDistance_tendsto_zero_iff_mem_geometric_fibre_limit
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x : ℕ → unitDisc) (a : unitDisc)
    (hproj : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hx : Tendsto x atTop (𝓝 a))
    (T : Set unitDisc) (hT : T.Nonempty) (hTc : IsClosed T)
    (hgeo : GeometricallyConverges
      (fun n => {b | (p n).projection b = F.orbit w n}) T) :
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ↔ a ∈ T := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  have ht := tendsto_orbitDistance_of_geometric_fibres F z w p x a hproj hx T hT hgeo
  constructor
  · intro hzero
    exact (hTc.mem_iff_infDist_zero hT).mpr (tendsto_nhds_unique ht hzero)
  · intro ha
    have hzero : discInfDist a T = 0 := Metric.infDist_zero_of_mem ha
    rwa [hzero] at ht

end MCWDClassification
