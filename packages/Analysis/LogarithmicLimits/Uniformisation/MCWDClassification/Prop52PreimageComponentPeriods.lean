module
public import MCWDClassification.Prop52ActualPlaneCoordinates

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A translation preserving a set preserves its based component once its
base point returns within that component. The reverse inclusion is proved
from the inverse translation, rather than assumed. -/
theorem prop52_component_translation_invariant
    (S : Set ℂ) (t : ℝ) (h0 : (0 : ℂ) ∈ S)
    (hp : MapsTo (fun ζ : ℂ => ζ + (t : ℂ)) S S)
    (hm : MapsTo (fun ζ : ℂ => ζ - (t : ℂ)) S S)
    (ht : (t : ℂ) ∈ connectedComponentIn S 0) :
    (fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn S 0 = connectedComponentIn S 0 := by
  have h0C := mem_connectedComponentIn h0
  have hplusC : (fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn S 0 ⊆
      connectedComponentIn S 0 := by
    have hc : IsPreconnected ((fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn S 0) := isPreconnected_connectedComponentIn.image
      (fun ζ : ℂ => ζ + (t : ℂ)) (continuous_id.add_const _).continuousOn
    have hmem : (t : ℂ) ∈ (fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn S 0 :=
      ⟨0, h0C, zero_add _⟩
    have hs : (fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn S 0 ⊆ S := by
      rintro w ⟨ζ, hζ, rfl⟩
      exact hp (connectedComponentIn_subset S 0 hζ)
    have h := hc.subset_connectedComponentIn hmem hs
    rw [← connectedComponentIn_eq ht] at h
    exact h
  have hminusC : (fun ζ : ℂ => ζ - (t : ℂ)) '' connectedComponentIn S 0 ⊆
      connectedComponentIn S 0 := by
    apply (isPreconnected_connectedComponentIn.image
      (fun ζ : ℂ => ζ - (t : ℂ)) (continuous_id.sub continuous_const).continuousOn).subset_connectedComponentIn
      (show (0 : ℂ) ∈ (fun ζ : ℂ => ζ - (t : ℂ)) '' connectedComponentIn S 0 from
        ⟨(t : ℂ), ht, sub_self _⟩)
    rintro w ⟨ζ, hζ, rfl⟩
    exact hm (connectedComponentIn_subset S 0 hζ)
  refine hplusC.antisymm ?_
  intro ζ hζ
  refine ⟨ζ - (t : ℂ), hminusC ⟨ζ, hζ, rfl⟩, sub_add_cancel _ _⟩

/-- The actual real fundamental segment in a preimage supplies the return
within its based component. No component invariance is assumed here. -/
theorem prop52_periodic_preimage_component
    (Ω A : Set ℂ) (p : ℂ → ℂ) (t : ℝ) (ht : 0 < t)
    (hΩ : ∀ (s : ℝ) ζ, ζ ∈ Ω → ζ + (s : ℂ) ∈ Ω)
    (hp : ∀ ζ ∈ Ω, p (ζ + (t : ℂ)) = p ζ)
    (htrace : ∀ s ∈ Icc (0 : ℝ) t, (s : ℂ) ∈ Ω ∧ p (s : ℂ) ∈ A) :
    (fun ζ : ℂ => ζ + (t : ℂ)) '' connectedComponentIn (Ω ∩ p ⁻¹' A) 0 =
      connectedComponentIn (Ω ∩ p ⁻¹' A) 0 := by
  let S := Ω ∩ p ⁻¹' A
  have h0 : (0 : ℂ) ∈ S := by simpa only [S, mem_inter_iff, mem_preimage, Complex.ofReal_zero] using htrace 0 ⟨le_rfl, ht.le⟩
  have hplus : MapsTo (fun ζ : ℂ => ζ + (t : ℂ)) S S := by
    intro ζ hζ
    exact ⟨hΩ t ζ hζ.1, by simpa only [mem_preimage, hp ζ hζ.1] using hζ.2⟩
  have hminus : MapsTo (fun ζ : ℂ => ζ - (t : ℂ)) S S := by
    intro ζ hζ
    have hm : ζ - (t : ℂ) ∈ Ω := by simpa only [Complex.ofReal_neg, sub_eq_add_neg] using hΩ (-t) ζ hζ.1
    have he : p (ζ - (t : ℂ)) = p ζ := by simpa only [sub_add_cancel] using (hp _ hm).symm
    exact ⟨hm, by simpa only [mem_preimage, he] using hζ.2⟩
  have hc : IsPreconnected ((fun s : ℝ => (s : ℂ)) '' Icc (0 : ℝ) t) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h0I : (0 : ℂ) ∈ (fun s : ℝ => (s : ℂ)) '' Icc (0 : ℝ) t :=
    ⟨0, ⟨le_rfl, ht.le⟩, Complex.ofReal_zero⟩
  have hsub : (fun s : ℝ => (s : ℂ)) '' Icc (0 : ℝ) t ⊆ S := by
    rintro ζ ⟨s, hs, rfl⟩
    exact htrace s hs
  have htC : (t : ℂ) ∈ connectedComponentIn S 0 :=
    hc.subset_connectedComponentIn h0I hsub ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩
  exact prop52_component_translation_invariant S t h0 hplus hminus htC

end MCWDClassification

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The actual full coordinate domains are invariant under every real
translation, as a consequence of their already proved full images. -/
theorem domain_add_real (C : Prop52FullCoordinateData A) (n : ℕ)
    (s : ℝ) (ζ : ℂ) (hζ : ζ ∈ (C.planeChart n).target) :
    ζ + (s : ℂ) ∈ (C.planeChart n).target := by
  rw [C.planeChart_target] at hζ ⊢
  rcases C.image n with hh | ⟨b, hb, hs⟩
  · rw [hh] at hζ ⊢
    simpa only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, add_zero] using hζ
  · rw [hs] at hζ ⊢
    simpa only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, add_zero] using hζ

/-- The round-annulus preimage component for the actual embedded universal
cover is open. Its eventual size and kernel exhaustion are separate goals. -/
theorem round_preimage_component_open (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (r R : ℝ) :
    IsOpen (connectedComponentIn
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
        {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) 0) := by
  have ho : IsOpen {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hp := (C.projectedCoordinate_mdifferentiableOn N n).continuousOn
  exact (hp.isOpen_inter_preimage (C.planeChart n).open_target ho).connectedComponentIn

/-- The actual preimage component is period-invariant whenever the real
fundamental segment is in the chosen round annulus. The hypothesis records
only this concrete containment; proving it for the largest annuli remains
the subsequent geometric step. -/
theorem round_preimage_component_periods (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, ∀ r R : ℝ,
      (∀ s ∈ Icc (0 : ℝ) (C.period n),
        (s : ℂ) ∈ (C.planeChart n).target ∧
          r < ‖C.projectedCoordinate N n (s : ℂ)‖ ∧
            ‖C.projectedCoordinate N n (s : ℂ)‖ < R) →
      (fun ζ : ℂ => ζ + (C.period n : ℂ)) '' connectedComponentIn
        ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
          {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) 0 =
      connectedComponentIn ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
        {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R}) 0 := by
  filter_upwards [C.projectedCoordinate_periods N] with n hn
  intro r R htrace
  exact MCWDClassification.prop52_periodic_preimage_component (C.planeChart n).target
    {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} (C.projectedCoordinate N n) (C.period n) hn.1
    (C.domain_add_real n) (fun ζ hζ => (hn.2 ζ hζ).2) htrace

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData


