module
public import MCWDClassification.OrbitDistanceEquicontinuity
public import MCWDClassification.OrbitBehaviour
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Equicontinuity upgrades pointwise convergence of the distances to
uniform convergence on each compact set, as in the cited Ferreira Lemma 3.1. -/
theorem orbitDistance_tendstoUniformlyOn_of_pointwise
    (F : HyperbolicSystem) (a : F.U 0) (u : F.U 0 → ℝ)
    (K : Set (F.U 0)) (hK : IsCompact K)
    (ht : ∀ x ∈ K, Tendsto (fun n => F.orbitDistance n x a) atTop (𝓝 (u x))) :
    TendstoUniformlyOn (fun n x => F.orbitDistance n x a) u atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : Equicontinuous (fun n (x : K) => F.orbitDistance n x a) :=
    (equicontinuous_restrict_iff _).mpr ((F.equicontinuous_orbitDistance a).equicontinuousOn K)
  have hp : Tendsto (fun n (x : K) => F.orbitDistance n x a) atTop
      (𝓝 (fun x : K => u x)) := tendsto_pi_nhds.mpr (fun x => ht x x.property)
  have hu := (he.tendsto_uniformFun_iff_pi atTop (fun x : K => u x)).mpr hp
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (UniformFun.tendsto_iff_tendstoUniformly.mp hu)

/-- Global contraction is uniform on compact sets relative to any base point. -/
theorem GloballyContracting.tendstoUniformlyOn_compact
    {F : HyperbolicSystem} (hF : F.GloballyContracting) (a : F.U 0)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => F.orbitDistance n x a) (fun _ => 0) atTop K :=
  F.orbitDistance_tendstoUniformlyOn_of_pointwise a (fun _ => 0) K hK
    (fun x _ => hF x a)

/-- Images of a compact set have uniformly shrinking pairwise distances
under global contraction; this is the shrinking-diameter step. -/
theorem GloballyContracting.eventually_compact_pair_distance_lt
    {F : HyperbolicSystem} (hF : F.GloballyContracting)
    (K : Set (F.U 0)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K, F.orbitDistance n x y < ε := by
  let a : F.U 0 := Classical.choice inferInstance
  have hu := hF.tendstoUniformlyOn_compact a K hK
  have hb := (Metric.tendstoUniformlyOn_iff.mp hu) (ε / 2) (half_pos hε)
  filter_upwards [hb] with n hn
  intro x hx y hy
  have hnx := hn x hx
  have hny := hn y hy
  have hpos (w : F.U 0) : 0 ≤ F.orbitDistance n w a := coverDistance_nonneg _ _ _
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hpos x)] at hnx
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hpos y)] at hny
  have htri := coverDistance_triangle (F.discCover n)
    (F.orbit x n) (F.orbit a n) (F.orbit y n)
  rw [coverDistance_comm (F.discCover n) (F.orbit a n) (F.orbit y n)] at htri
  change F.orbitDistance n x y ≤ F.orbitDistance n x a + F.orbitDistance n y a at htri
  linarith
end MCWDClassification.HyperbolicSystem

