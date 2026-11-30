module
public import MCWDClassification.Prop52FundamentalSegmentLifts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- Every constructed strip/half-plane contains the entire real axis. -/
theorem real_axis_mem_domain (C : Prop52FullCoordinateData A) (n : ℕ) (s : ℝ) :
    (s : ℂ) ∈ (C.planeChart n).target := by
  rw [planeChart_target]
  rcases C.image n with hh | ⟨b, hb, hs⟩
  · rw [hh]
    simp only [mem_ofPred_eq, Complex.ofReal_im]
    norm_num
  · rw [hs]
    simpa only [mem_ofPred_eq, Complex.ofReal_im] using And.intro (by norm_num : (-1 : ℝ) < 0) hb

/-- The SAME full coordinate is injective on disc points. -/
theorem coordinate_disc_injective (C : Prop52FullCoordinateData A) (n : ℕ) :
    Injective (fun a : unitDisc => C.coordinate n a) := by
  intro a b hab
  apply Subtype.ext
  exact C.injective n a.property b.property hab

/-- The actual continuous lift of the real axis in the constructed full
coordinate. It uses the actual inverse chart, not an arbitrary lift choice. -/
def realLift (C : Prop52FullCoordinateData A) (n : ℕ) : C(ℝ, unitDisc) := by
  have hm (s : ℝ) : (C.planeChart n).symm (s : ℂ) ∈ unitDisc := by
    simpa only [planeChart_source, unitDisc, TopologicalSpace.Opens.mem_mk] using
      (C.planeChart n).map_target (C.real_axis_mem_domain n s)
  have he : Continuous (fun s : ℝ => (C.planeChart n).symm (s : ℂ)) :=
    (C.planeChart n).continuousOn_symm.comp_continuous Complex.continuous_ofReal
      (C.real_axis_mem_domain n)
  exact ⟨fun s => ⟨(C.planeChart n).symm (s : ℂ), hm s⟩, he.subtype_mk hm⟩
@[simp] theorem realLift_coe (C : Prop52FullCoordinateData A) (n : ℕ) (s : ℝ) :
    (C.realLift n s : ℂ) = (C.planeChart n).symm (s : ℂ) := rfl
@[simp] theorem realLift_coordinate (C : Prop52FullCoordinateData A) (n : ℕ) (s : ℝ) :
    C.coordinate n (C.realLift n s) = (s : ℂ) := by
  rw [realLift_coe]
  simpa only [planeChart_apply] using (C.planeChart n).right_inv (C.real_axis_mem_domain n s)

@[simp] theorem realLift_zero (C : Prop52FullCoordinateData A) (n : ℕ) :
    C.realLift n 0 = discZero := by
  apply C.coordinate_disc_injective n
  change C.coordinate n (C.realLift n 0) = C.coordinate n discZero
  rw [realLift_coordinate]
  exact (C.zero n).symm

theorem realLift_injective (C : Prop52FullCoordinateData A) (n : ℕ) :
    Injective (C.realLift n) := by
  intro s t hst
  have h := congrArg (fun a : unitDisc => C.coordinate n a) hst
  rw [realLift_coordinate, realLift_coordinate] at h
  exact Complex.ofReal_injective h

/-- The actual real-axis lift intertwines the SAME minimizing generator
with addition by the constructed positive period. -/
theorem realLift_translation (C : Prop52FullCoordinateData A) :
    ∀ᶠ n in atTop, 0 < C.period n ∧ ∀ s : ℝ,
      C.realLift n (s + C.period n) = (C.generator n).val.val (C.realLift n s) := by
  filter_upwards [C.translation] with n hn
  refine ⟨hn.1, ?_⟩
  intro s
  apply C.coordinate_disc_injective n
  change C.coordinate n (C.realLift n (s + C.period n)) = C.coordinate n ((C.generator n).val.val (C.realLift n s))
  rw [realLift_coordinate, hn.2, realLift_coordinate]
  exact Complex.ofReal_add _ _

/-- Uniform shrinking of the actual fundamental segment, in the continuous
real-axis lift used for the projected curve. -/
theorem realLift_fundamental_small (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (C.period n), ‖(C.realLift n s : ℂ)‖ < ε := by
  filter_upwards [C.fundamental_segment_inverse_small hc ε hε] with n hn
  intro s hs
  rw [realLift_coe]
  exact (hn s hs).2

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData


