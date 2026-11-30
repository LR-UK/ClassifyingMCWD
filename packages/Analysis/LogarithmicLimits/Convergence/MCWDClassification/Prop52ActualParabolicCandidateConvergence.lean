module
public import MCWDClassification.Prop52ActualParabolicEndpointScales
public import MCWDClassification.Prop52ParabolicZeroScaleLimit

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Instantiate the coalescing-log limit at the varying Cayley maps.
Their images of a compact disc set lie in one compact set by joint
continuity on Circle times that set; no varying-point bound is assumed. -/
theorem prop52_coalescing_log_of_cayley_parameters_tendsto
    (ε : ℕ → ℝ) (hpos : ∀ᶠ n in atTop, 0 ≤ ε n) (ht : Tendsto ε atTop (𝓝 0))
    (a : ℕ → Circle) (p : Circle) (ha : Tendsto a atTop (𝓝 p)) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : unitDisc) => if ε n = 0 then boundaryCayley (a n) z - Complex.I else
        (Complex.log (1 + (ε n : ℂ) * boundaryCayley (a n) z) -
          Complex.log (1 + (ε n : ℂ) * Complex.I)) /
          ((Complex.log (1 + (ε n : ℂ) * Complex.I)).im : ℂ))
      (fun z : unitDisc => boundaryCayley p z - Complex.I) atTop := by
  let Q (n : ℕ) (w : ℂ) := if ε n = 0 then w - Complex.I else
    (Complex.log (1 + (ε n : ℂ) * w) - Complex.log (1 + (ε n : ℂ) * Complex.I)) /
      ((Complex.log (1 + (ε n : ℂ) * Complex.I)).im : ℂ)
  have hQ := prop52_zero_extended_normalized_log_tendstoLocallyUniformly ε hpos ht
  have hC := prop52_normalized_cayley_coordinates_tendsto ha
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  let L : Set ℂ := (fun r : Circle × unitDisc => boundaryCayley r.1 r.2) ''
    ((univ : Set Circle) ×ˢ K)
  have hL : IsCompact L :=
    (isCompact_univ.prod hK).image prop52_boundaryCayley_jointly_continuous
  have hQU : TendstoUniformlyOn Q (fun w => w - Complex.I) atTop L :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hQ) L hL
  have hCU : TendstoUniformlyOn
      (fun n (z : unitDisc) => boundaryCayley (a n) z - Complex.I)
      (fun z : unitDisc => boundaryCayley p z - Complex.I) atTop K :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hC) K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hQU) (δ / 2) (half_pos hδ),
    (Metric.tendstoUniformlyOn_iff.mp hCU) (δ / 2) (half_pos hδ)] with n hQn hCn
  intro z hz
  have hmem : boundaryCayley (a n) z ∈ L :=
    ⟨(a n, z), ⟨mem_univ _, hz⟩, rfl⟩
  have h1 := hCn z hz
  have h2 := hQn (boundaryCayley (a n) z) hmem
  have htri := dist_triangle (boundaryCayley p z - Complex.I)
    (boundaryCayley (a n) z - Complex.I) (Q n (boundaryCayley (a n) z))
  change dist (boundaryCayley p z - Complex.I) (Q n (boundaryCayley (a n) z)) < δ
  linarith

namespace PreferredDiscLift.AnnularCoordinateData

/-- The ACTUAL parabolic-limit endpoint scales yield converging normalized
coordinate candidates, including parabolic finite stages. Full-image and
translation properties of these formulas remain separate geometric steps. -/
theorem prop52_actual_parabolic_coordinate_candidates_converge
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
      let ε (n : ℕ) := -((boundaryCayley (a n) (b n : ℂ)).re)⁻¹
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoLocallyUniformly
        (fun (n : ℕ) (z : unitDisc) => if ε n = 0 then boundaryCayley (a n) z - Complex.I else
          (Complex.log (1 + (ε n : ℂ) * boundaryCayley (a n) z) -
            Complex.log (1 + (ε n : ℂ) * Complex.I)) /
            ((Complex.log (1 + (ε n : ℂ) * Complex.I)).im : ℂ))
        (fun z : unitDisc => boundaryCayley p z - Complex.I) atTop := by
  obtain ⟨a, b, hpair, hcentre, ha, hb, hpos, ht⟩ :=
    A.prop52_actual_parabolic_oriented_endpoint_scales hgeom σ hσ p hfixed γ hne hγ
  exact ⟨a, b, hpair, hcentre, ha, hb, hpos, ht,
    prop52_coalescing_log_of_cayley_parameters_tendsto _ (Eventually.of_forall hpos) ht a p ha⟩

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
