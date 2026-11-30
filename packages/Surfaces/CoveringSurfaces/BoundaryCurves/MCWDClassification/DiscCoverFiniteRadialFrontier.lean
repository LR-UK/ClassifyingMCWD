module
public import MCWDClassification.RadialPathClosedIntervalExtension

@[expose] public section
open Set Filter Topology Function Metric AreaDeficit.Surfaces
open scoped unitInterval Manifold
noncomputable section
namespace MCWDClassification

/-- A finite radial limit of an actual disc covering belongs to the
frontier of its plane target. An interior limit would extend the projected
radius to a closed path; uniqueness of its covering lift would extend a
unit radius to a point still inside the disc. -/
theorem discCover_finite_radial_limit_mem_frontier
    (D : TopologicalSpace.Opens ℂ) (p : DiscCover D)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (w : ℂ)
    (hw : Tendsto (fun r => (p.projection (discRadiusPoint ζ hζ r) : ℂ))
      radialApproach (𝓝 w)) : w ∈ frontier (D : Set ℂ) := by
  let : Nonempty (Ico (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : NeBot radialApproach := by rw [radialApproach_eq_atTop]; infer_instance
  have hwcl : w ∈ closure (D : Set ℂ) :=
    isClosed_closure.mem_of_tendsto hw
      (Eventually.of_forall fun r => subset_closure (p.projection _).property)
  rw [D.isOpen.frontier_eq]
  refine ⟨hwcl, ?_⟩
  intro hwD
  let R : Ico (0 : ℝ) 1 → unitDisc := discRadiusPoint ζ hζ
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul_const ζ
  let g : Ico (0 : ℝ) 1 → D := fun r => p.projection (R r)
  have hg : Continuous g := p.continuous.comp hR
  have hgw : Tendsto g radialApproach (𝓝 (⟨w, hwD⟩ : D)) :=
    tendsto_subtype_rng.mpr hw
  obtain ⟨G, hG1, hG⟩ := exists_closed_interval_extension_of_radial_limit g hg ⟨w, hwD⟩ hgw
  let r0 : Ico (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have hzero : G 0 = p.projection (R r0) := by
    calc G 0 = G ⟨r0, r0.property.1, r0.property.2.le⟩ := congrArg G (Subtype.ext rfl)
         _ = p.projection (R r0) := hG r0
  let Γ := p.covering.liftPath G (R r0) hzero
  let ι : Ico (0 : ℝ) 1 → I := fun r => ⟨r, r.property.1, r.property.2.le⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace (Ico (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have hsame : (fun r => Γ (ι r)) = R := by
    exact p.covering.eq_of_comp_eq (Γ.continuous.comp hι) hR
      (funext fun r =>
        (congrFun (p.covering.liftPath_lifts G (R r0) hzero) (ι r)).trans (hG r))
      r0 (by
        have hi : ι r0 = (0 : I) := Subtype.ext rfl
        rw [hi]
        exact p.covering.liftPath_zero G (R r0) hzero)
  have hιlim : Tendsto ι radialApproach (𝓝 (1 : I)) :=
    tendsto_subtype_rng.mpr tendsto_comap
  have hnorm : Tendsto (fun r => ‖(Γ (ι r) : ℂ)‖) radialApproach
      (𝓝 ‖(Γ 1 : ℂ)‖) :=
    (continuous_norm.comp (continuous_subtype_val.comp Γ.continuous)).tendsto _ |>.comp hιlim
  have hnormR : Tendsto (fun r => ‖(R r : ℂ)‖) radialApproach (𝓝 (1 : ℝ)) := by
    have heq : (fun r => ‖(R r : ℂ)‖) = fun r : Ico (0 : ℝ) 1 => (r : ℝ) := by
      funext r
      simp [R, discRadiusPoint, hζ, abs_of_nonneg r.property.1]
    rw [heq]
    exact tendsto_comap
  have he : ‖(Γ 1 : ℂ)‖ = 1 := by
    have hn := hnorm.congr' (Eventually.of_forall fun r =>
      congrArg (fun a : unitDisc => ‖(a : ℂ)‖) (congrFun hsame r))
    exact tendsto_nhds_unique hn hnormR
  have hlt := mem_ball_zero_iff.mp (Γ 1).property
  exact (ne_of_lt hlt) he

end MCWDClassification
