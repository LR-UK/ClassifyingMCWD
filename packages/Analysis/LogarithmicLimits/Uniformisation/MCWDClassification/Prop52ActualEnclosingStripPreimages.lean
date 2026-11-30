module
public import MCWDClassification.Prop52HeightComponentNeighbourhood

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Actual enclosing annuli can be chosen so that their ACTUAL based full-
coordinate preimages contain a common horizontal strip around the real axis.
The annuli and strip containment are constructed; none is a source hypothesis.
This is still the enclosing-ring stage, before centred-round extraction. -/
theorem exists_actual_enclosing_annuli_with_strip_preimages
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {D : ∀ n, SingularAnalyticFoliation (F.U n)} (N : Prop52NormalizedPlaneData F z u D) :
    ∃ (Ω : ℕ → TopologicalSpace.Opens ℂ) (T : ℕ → Set ℂ) (δ : ℝ), 0 < δ ∧
      (∀ n, T n = connectedComponentIn
        ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0) ∧
      (∀ᶠ n in atTop, IsConnected (Ω n : Set ℂ) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (Ω n) ρ) ∧
        (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) ∧ (1 : ℂ) ∈ Ω n ∧
        range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) ⊆ Ω n ∧
        {ζ : ℂ | |ζ.im| < δ} ⊆ T n) ∧
      Tendsto (fun n => conformalAnnulusModulus (Ω n)) atTop (𝓝 ⊤) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S⟩ :=
    A.prop52_exists_retained_rectangle_around_zero
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  have h0 : l < (c discZero).im ∧ (c discZero).im < r := by
    rw [hrect] at h0S
    exact ⟨h0S.2.2.1, h0S.2.2.2⟩
  have hcomponent : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := hB.mono fun _ hn => hn.2.2.2.2
  obtain ⟨δ, hδ, hstrip⟩ := C.exists_common_strip_in_actual_height_component_preimages hc u hu N l r h0 B hcomponent
  let Ω n := N.imageRegion (n + A.cutoff) (B n)
  let T n := connectedComponentIn
    ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0
  have heq : (fun n => conformalAnnulusModulus (Ω n)) =ᶠ[atTop]
      (fun n => conformalAnnulusModulus (B n)) := by
    filter_upwards [hB] with n hn
    obtain ⟨ρ, hρ, hρ1, hm⟩ := hn.2.1
    exact (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).2
  refine ⟨Ω, T, δ, hδ, fun _ => rfl, ?_, hmod.congr' heq.symm⟩
  filter_upwards [hB, hstrip] with n hn hs
  obtain ⟨hconn, ⟨ρ, hρ, hρ1, hm⟩, hbase, hcurve, _⟩ := hn
  refine ⟨hconn.image _ (N.holomorphic _).continuous.continuousOn,
    ⟨ρ, hρ, hρ1, (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).1⟩,
    ?_, ⟨F.orbit z _, hbase, N.base_one _⟩, ?_, hs⟩
  · rintro w ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩
  · rintro w ⟨s, rfl⟩
    refine ⟨(P.cover (n + A.cutoff)).projection (C.realLift n s), hcurve (mem_range_self s), ?_⟩
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rw [realLift_coordinate] at h
    exact h.symm
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
