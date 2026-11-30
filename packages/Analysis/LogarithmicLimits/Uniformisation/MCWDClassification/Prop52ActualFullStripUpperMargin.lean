module
public import MCWDClassification.Prop52FundamentalSegmentLifts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The actual full strips have a fixed positive upper margin above the
marked real axis. Derived from the constructed coordinate kernel, rather
than assuming an upper-height bound on the source system. -/
theorem exists_eventual_full_strip_upper_margin
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      {ζ : ℂ | -1 < ζ.im ∧ ζ.im < δ} ⊆ (C.planeChart n).target := by
  have h0 : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source
      (show (0 : ℂ) ∈ (retainedPlaneChart A hc).source by
        rw [retainedPlaneChart_source]; exact mem_ball_self zero_lt_one)
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hx : (δ : ℂ)*Complex.I ∈ (retainedPlaneChart A hc).target := by
    apply hrsub
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg hδ.le]
    exact half_lt_self hr
  have he := C.eventually_compact_subset_full_domains hc {(δ : ℂ)*Complex.I}
    isCompact_singleton (singleton_subset_iff.mpr hx)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with n hn
  have hi : (δ : ℂ)*Complex.I ∈ (C.planeChart n).target := hn (mem_singleton _)
  rw [planeChart_target] at hi ⊢
  rcases C.image n with hh | ⟨b,hb,hs⟩
  · rw [hh]
    exact fun _ h => h.1
  · rw [hs] at hi ⊢
    have hδb : δ < b := by simpa only [mem_ofPred_eq,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] using hi.2
    exact fun _ h => ⟨h.1,h.2.trans hδb⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
