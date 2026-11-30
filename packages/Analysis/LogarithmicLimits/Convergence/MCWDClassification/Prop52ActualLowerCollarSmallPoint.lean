module
public import MCWDClassification.Prop52ActualCoverConvergence
public import MCWDClassification.Prop52NormalizedRadialRadii

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- Every fixed negative height above-1 belongs to the SAME retained full
coordinate target, by its actual strip/half-plane model. -/
theorem retained_negative_height_mem_target
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (y : ℝ) (hy1 : -1 < y) (hy0 : y < 0) :
    (y : ℂ)*Complex.I ∈ (retainedPlaneChart A hc).target := by
  rw [A.prop52_retained_target_affine_iff hc]
  have hb := A.prop52_coordinate_im_pos discZero
  have hbase : c discZero ∈ A.domain := by
    rw [←A.coordinate_eq]
    exact A.forward_maps discZero.property
  have him : (c discZero+((c discZero).im : ℂ)*((y : ℂ)*Complex.I)).im =
      (c discZero).im*(1+y) := by simp;ring
  rcases A.domain_model with hd | ⟨h,hd⟩
  · rw [hd]
    change 0 < (c discZero+((c discZero).im : ℂ)*((y : ℂ)*Complex.I)).im
    rw [him]
    exact mul_pos hb (by linarith)
  · rw [hd] at hbase ⊢
    change 0 < (c discZero+((c discZero).im : ℂ)*((y : ℂ)*Complex.I)).im ∧
      (c discZero+((c discZero).im : ℂ)*((y : ℂ)*Complex.I)).im < h
    rw [him]
    exact ⟨mul_pos hb (by linarith),lt_trans (by nlinarith) hbase.2⟩

namespace ActualPrimitiveCoverFamily
variable {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- Fixed negative retained heights have actual physical image tending to0,
from the derived cover limit and the SAME positive shrinking period. -/
theorem actual_projected_norm_tendsto_zero_of_negative_height
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (ζ : ℂ) (hζ : ζ ∈ (retainedPlaneChart A hc).target) (hζi : ζ.im < 0) :
    Tendsto (fun n => ‖C.projectedCoordinate N n ζ‖) atTop (𝓝 0) := by
  have hfull := (B.actual_raw_and_full_cover_tendsto_identity hc hu hrec hnon hD).2
  have hq : Tendsto (fun n => (B.cover n ζ).im) atTop (𝓝 ζ.im) :=
    (Complex.continuous_im.tendsto ζ).comp (hfull.tendsto_at hζ)
  have hpos : ∀ᶠ n in atTop, 0 < C.period n := C.translation.mono fun _ hn => hn.1
  have hlim := (prop52_normalized_model_radii_expand (fun n => (B.cover n ζ).im) C.period
    (ζ.im-1) 0 ζ.im (by linarith) hζi hq C.period_limit hpos).1
  have hdom := C.eventually_compact_subset_full_domains hc {ζ} isCompact_singleton
    (singleton_subset_iff.mpr hζ)
  have heq : ∀ᶠ n in atTop, ‖C.projectedCoordinate N n ζ‖ =
      Real.exp (-(2*Real.pi/C.period n)*(0-(B.cover n ζ).im)) := by
    filter_upwards [B.data,hdom] with n hn hd
    obtain ⟨_,_,_,_,_,_,_,hE,_⟩ := hn
    rw [←hE ζ (hd (mem_singleton ζ)),norm_translationExp,Complex.neg_im]
    congr 1
    ring
  exact hlim.congr' (heq.mono fun _ hn => hn.symm)

/-- The ACTUAL lower collar contains a point in every fixed positive-radius
ball eventually. This chooses its Jordan-cell order without assuming one. -/
theorem eventually_lower_collar_has_small_point
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (K m : ℝ) (hm : 0 < m) :
    ∀ᶠ n in atTop, ∃ w ∈ C.projectedCoordinate N n ''
      {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0}, ‖w‖ < m := by
  let ζ : ℂ := ((-1/2 : ℝ) : ℂ)*Complex.I
  have hζ : ζ ∈ (retainedPlaneChart A hc).target :=
    retained_negative_height_mem_target hc (-1/2) (by norm_num) (by norm_num)
  have hζi : ζ.im = -1/2 := by simp [ζ]
  have hlim := B.actual_projected_norm_tendsto_zero_of_negative_height hc hu hrec hnon hD ζ hζ
    (by rw [hζi];norm_num)
  have hKlim : Tendsto (fun n => K*C.period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul C.period_limit
  filter_upwards [hlim.eventually (gt_mem_nhds hm),hKlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hKn
  refine ⟨C.projectedCoordinate N n ζ,⟨ζ,?_,rfl⟩,hn⟩
  change -1+K*C.period n < ζ.im ∧ ζ.im < 0
  rw [hζi]
  constructor <;> linarith
end ActualPrimitiveCoverFamily
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
