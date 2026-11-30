module
public import MCWDClassification.Prop52ParabolicEndpointScales

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Construct endpoint orientation and the vanishing nonnegative scale
from the ACTUAL small deck returns in the parabolic retained-limit branch.
Repeated roots at parabolic finite stages are retained, not excluded. -/
theorem prop52_actual_parabolic_oriented_endpoint_scales
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ a b : ℕ → Circle,
      (∀ n, discBoundaryFixedPoints (γ n).val = {⟨a n, by simp⟩, ⟨b n, by simp⟩}) ∧
      (∀ n, (boundaryCayley (a n) (b n : ℂ)).re ≤ 0) ∧
      Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 p) ∧
      (∀ n, 0 ≤ -((boundaryCayley (a n) (b n : ℂ)).re)⁻¹) ∧
      Tendsto (fun n => -((boundaryCayley (a n) (b n : ℂ)).re)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  classical
  choose u v hu hv hpair hsum using fun n => prop52_free_discAut_boundary_pair_data
    (γ n).val (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (γ n) (hne n))
  let α (n : ℕ) : Circle := ⟨(u n : ℂ), mem_sphere_zero_iff_norm.mpr (hu n).1⟩
  let β (n : ℕ) : Circle := ⟨(v n : ℂ), mem_sphere_zero_iff_norm.mpr (hv n).1⟩
  let a (n : ℕ) : Circle := if (boundaryCayley (α n) (β n : ℂ)).re ≤ 0 then α n else β n
  let b (n : ℕ) : Circle := if (boundaryCayley (α n) (β n : ℂ)).re ≤ 0 then β n else α n
  have hab (n : ℕ) : discBoundaryFixedPoints (γ n).val =
      {(⟨a n, by simp⟩ : ClosedDisc), ⟨b n, by simp⟩} := by
    dsimp [a, b]
    split_ifs with hn
    · exact hpair n
    · exact (hpair n).trans (Set.pair_comm _ _)
  have hcentre (n : ℕ) : (boundaryCayley (a n) (b n : ℂ)).re ≤ 0 := by
    dsimp [a, b]
    split_ifs with hn
    · exact hn
    · rw [prop52_boundary_cayley_pair_swap, Complex.neg_re]
      linarith [lt_of_not_ge hn]
  let ac (n : ℕ) : ClosedDisc := ⟨a n, by simp⟩
  let bc (n : ℕ) : ClosedDisc := ⟨b n, by simp⟩
  let pc : ClosedDisc := ⟨p, by simp⟩
  have haC : Tendsto ac atTop (𝓝 pc) := A.prop52_actual_parabolic_boundary_endpoints_tendsto
    hgeom σ hσ pc hfixed γ hne hγ ac (fun n => by rw [hab n]; exact mem_insert _ _)
  have hbC : Tendsto bc atTop (𝓝 pc) := A.prop52_actual_parabolic_boundary_endpoints_tendsto
    hgeom σ hσ pc hfixed γ hne hγ bc (fun n => by rw [hab n]; exact mem_insert_of_mem _ (mem_singleton _))
  have ha : Tendsto a atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (p : ℂ))
    exact (continuous_subtype_val : Continuous (fun v : ClosedDisc => (v : ℂ))).continuousAt.tendsto.comp haC
  have hb : Tendsto b atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (b n : ℂ)) atTop (𝓝 (p : ℂ))
    exact (continuous_subtype_val : Continuous (fun v : ClosedDisc => (v : ℂ))).continuousAt.tendsto.comp hbC
  obtain ⟨hpos, ht⟩ := prop52_nonnegative_coalescence_scales ha hb hcentre
  exact ⟨a, b, hab, hcentre, ha, hb, hpos, ht⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
