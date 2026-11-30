module
public import MCWDClassification.Prop52ActualPreimageComponents

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL based preimages of the constructed enclosing ring domains
are open, connected, contain the whole real axis, are invariant under the
SAME positive periods, and project onto their whole ring domains. This is
preimage geometry before centred-round-annulus extraction/kernel exhaustion. -/
theorem exists_actual_enclosing_ring_preimages
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∃ (Ω : ℕ → TopologicalSpace.Opens ℂ) (T : ℕ → Set ℂ),
      (∀ n, T n = connectedComponentIn
        ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0) ∧
      (∀ᶠ n in atTop, IsConnected (Ω n : Set ℂ) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (Ω n) ρ) ∧
        (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) ∧ (1 : ℂ) ∈ Ω n ∧
        (0 : ℂ) ∈ prop52BoundedSide (Ω n : Set ℂ) ∧
        IsOpen (T n) ∧ IsConnected (T n) ∧ range (fun s : ℝ => (s : ℂ)) ⊆ T n ∧
        (fun ζ : ℂ => ζ + (C.period n : ℂ)) '' T n = T n ∧
        (C.projectedCoordinate N n) '' T n = (Ω n : Set ℂ)) ∧
      Tendsto (fun n => conformalAnnulusModulus (Ω n)) atTop (𝓝 ⊤) := by
  obtain ⟨Ω, hΩ, hmod⟩ := C.exists_actual_plane_enclosing_annuli_separating_zero hc u hu D hD N
  let T n := connectedComponentIn
    ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0
  refine ⟨Ω, T, fun _ => rfl, ?_, hmod⟩
  filter_upwards [hΩ, C.projectedCoordinate_periods N] with n hn hp
  obtain ⟨hconn, hm, hΩrange, h1, hcurve, hzero⟩ := hn
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ (C.planeChart n).target ∩
      (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ) := by
    intro s
    exact ⟨C.real_axis_mem_domain n s, hcurve (mem_range_self s)⟩
  have h0 : (0 : ℂ) ∈ (C.planeChart n).target ∩
      (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ) := by
    simpa only [Complex.ofReal_zero] using hreal 0
  have hall : range (fun s : ℝ => (s : ℂ)) ⊆ T n := by
    apply (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn
      (show (0 : ℂ) ∈ range (fun s : ℝ => (s : ℂ)) from ⟨0, Complex.ofReal_zero⟩)
    rintro ζ ⟨s, rfl⟩
    exact hreal s
  have hperiod := MCWDClassification.prop52_periodic_preimage_component
    (C.planeChart n).target (Ω n : Set ℂ) (C.projectedCoordinate N n) (C.period n) hp.1
    (C.domain_add_real n) (fun ζ hζ => (hp.2 ζ hζ).2) (fun s _ => hreal s)
  exact ⟨hconn, hm, hΩrange, h1, hzero,
    C.preimage_component_open N n (Ω n) (Ω n).isOpen,
    ⟨⟨0, mem_connectedComponentIn h0⟩, isPreconnected_connectedComponentIn⟩,
    hall, hperiod, C.preimage_component_image N n (Ω n) (Ω n).isOpen hconn hΩrange h1⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
