module
public import MCWDClassification.Prop52UnivalentImageKernel

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- On compact target sets the actual inverse functions converge, and the
compact set is eventually contained in the varying images. This is the
inverse statement needed when transporting compact strip sets into the disc. -/
theorem prop52_compact_target_inverse_stability
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : AnalyticOnNhd ℂ (e : ℂ → ℂ) e.source)
    (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) e.source)
    (hi : ∀ n, InjOn (f n) e.source)
    (hconv : TendstoLocallyUniformlyOn f (e : ℂ → ℂ) atTop e.source)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ e.target)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, K ⊆ f n '' e.source ∧
      ∀ w ∈ K, dist (invFunOn (f n) e.source w) (e.symm w) < ε := by
  have hc : IsCompact ((e.symm : ℂ → ℂ) '' K) :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  have hs : (e.symm : ℂ → ℂ) '' K ⊆ e.source := by
    rintro a ⟨w, hw, rfl⟩
    exact e.map_target (hKt hw)
  filter_upwards [prop52_compact_source_inverse_stability e.open_source f e hf he e.injOn
    hconv _ hc hs ε hε] with n hn
  have hpre (w : ℂ) (hw : w ∈ K) :
      ∃ b ∈ e.source, f n b = w ∧ dist (e.symm w) b < ε := by
    obtain ⟨b, hb, heq, hdist⟩ := hn (e.symm w) ⟨w, hw, rfl⟩
    exact ⟨b, hb, heq.trans (e.right_inv (hKt hw)), hdist⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨b, hb, heq, _⟩ := hpre w hw
    exact ⟨b, hb, heq⟩
  · obtain ⟨b, hb, heq, hdist⟩ := hpre w hw
    have hInv : invFunOn (f n) e.source w = b := by
      rw [← heq]
      exact (hi n).leftInvOn_invFunOn hb
    rw [hInv, dist_comm]
    exact hdist

namespace PreferredDiscLift.AnnularCoordinateData

/-- The explicit normalized retained map is holomorphic and injective on
its actual disc domain; the inverse identities retained in A prove injectivity. -/
theorem prop52_normalized_retained_coordinate_geometry
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    let q := fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)
    AnalyticOnNhd ℂ (planeExtension q) (ball (0 : ℂ) 1) ∧
      InjOn (planeExtension q) (ball (0 : ℂ) 1) := by
  dsimp only
  let q := fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)
  have hpos := A.prop52_coordinate_im_pos discZero
  have hne : ((c discZero).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hqhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := by
    have hp : Differentiable ℂ (fun w : ℂ => (w - c discZero) * (((c discZero).im : ℂ)⁻¹)) :=
      (differentiable_id.sub_const _).mul_const _
    simpa only [q, div_eq_mul_inv, Function.comp_def] using hp.mdifferentiable.comp hc
  refine ⟨(planeExtension_differentiableOn hqhol).analyticOnNhd isOpen_ball, ?_⟩
  intro a ha b hb hab
  let va : unitDisc := ⟨a, ha⟩
  let vb : unitDisc := ⟨b, hb⟩
  have hqa : planeExtension q a = q va := planeExtension_coe q va
  have hqb : planeExtension q b = q vb := planeExtension_coe q vb
  change planeExtension q a = planeExtension q b at hab
  rw [hqa, hqb] at hab
  have hmul := congrArg (fun w : ℂ => w * ((c discZero).im : ℂ)) hab
  dsimp only [q] at hmul
  simp only [div_mul_cancel₀ _ hne] at hmul
  have hcc : c va = c vb := sub_left_inj.mp hmul
  have hinv := congrArg A.inverse hcc
  rw [← A.coordinate_eq va, ← A.coordinate_eq vb,
    A.left_inverse a ha, A.left_inverse b hb] at hinv
  exact hinv

/-- The actual constructed family has uniformly nearby inverse images of
all normalized retained coordinate values on every compact disc set. No
inverse convergence or compact-lift conclusion is assumed here. -/
theorem prop52_actual_coordinate_inverse_stability
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball (0 : ℂ) 1))
    (hconv : TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
      (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) atTop)
    (K : Set unitDisc) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ K, ∃ b : unitDisc,
      f n b = (c a - c discZero) / ((c discZero).im : ℂ) ∧ dist a b < ε := by
  let q := fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)
  obtain ⟨hqa, hqi⟩ := A.prop52_normalized_retained_coordinate_geometry hc
  have hext : TendstoLocallyUniformlyOn f (planeExtension q) atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    change TendstoLocallyUniformly (fun n (a : unitDisc) => f n a)
      (fun a : unitDisc => planeExtension q (a : ℂ)) atTop
    exact hconv.congr_right (fun a => (planeExtension_coe q a).symm)
  have hKC : IsCompact ((fun a : unitDisc => (a : ℂ)) '' K) := hK.image continuous_subtype_val
  have hKsub : (fun a : unitDisc => (a : ℂ)) '' K ⊆ ball (0 : ℂ) 1 := by
    rintro a ⟨v, _, rfl⟩
    exact v.property
  filter_upwards [prop52_compact_source_inverse_stability isOpen_ball f (planeExtension q)
    hf hqa hqi hext _ hKC hKsub ε hε] with n hn
  intro a ha
  obtain ⟨b, hb, heq, hdist⟩ := hn a ⟨a, ha, rfl⟩
  exact ⟨⟨b, hb⟩, heq.trans (planeExtension_coe q a), hdist⟩

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification


