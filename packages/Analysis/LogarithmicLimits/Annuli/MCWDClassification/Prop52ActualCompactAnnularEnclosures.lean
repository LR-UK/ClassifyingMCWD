module
public import MCWDClassification.Prop52RetainedCompactRectangles

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- For ANY compact convex part of the limiting full strip/half-plane
through0, the actual Section4.7 annuli can be chosen so that their ACTUAL
based full-coordinate preimages contain that compact set at all late times.
The annuli have diverging modulus; no rectangle, height or containment is
an extra source input. They may depend on the compact set at this stage. -/
theorem exists_actual_enclosing_annuli_for_compact_coordinates
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {D : ∀ n, SingularAnalyticFoliation (F.U n)} (N : Prop52NormalizedPlaneData F z u D)
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K) :
    ∃ (Ω : ℕ → TopologicalSpace.Opens ℂ) (T : ℕ → Set ℂ),
      (∀ n, T n = connectedComponentIn
        ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0) ∧
      (∀ᶠ n in atTop, IsConnected (Ω n : Set ℂ) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (Ω n) ρ) ∧
        (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) ∧ (1 : ℂ) ∈ Ω n ∧
        range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) ⊆ Ω n ∧ K ⊆ T n) ∧
      Tendsto (fun n => conformalAnnulusModulus (Ω n)) atTop (𝓝 ⊤) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S, hKinside⟩ :=
    A.prop52_retained_rectangle_for_compact_coordinates hc K hK hKt h0K
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  have hmargins : ∀ ζ ∈ K, l < (c discZero).im * (ζ.im + 1) ∧
      (c discZero).im * (ζ.im + 1) < r := by
    intro ζ hζ
    have h := hKinside ζ hζ
    rw [hrect] at h
    have him : (c discZero + ((c discZero).im : ℂ) * ζ).im = (c discZero).im * (ζ.im + 1) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    have hheight : l < (c discZero + ((c discZero).im : ℂ) * ζ).im ∧
        (c discZero + ((c discZero).im : ℂ) * ζ).im < r := h.2.2
    simpa only [him] using hheight
  have hcomponent : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := hB.mono fun _ hn => hn.2.2.2.2
  have hKpre := C.eventual_compact_coordinate_subset_actual_band_preimage hc u hu N
    K hK hKc hKt h0K l r hmargins B hcomponent
  let Ω n := N.imageRegion (n + A.cutoff) (B n)
  let T n := connectedComponentIn
    ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' (Ω n : Set ℂ)) 0
  have heq : (fun n => conformalAnnulusModulus (Ω n)) =ᶠ[atTop]
      (fun n => conformalAnnulusModulus (B n)) := by
    filter_upwards [hB] with n hn
    obtain ⟨ρ, hρ, hρ1, hm⟩ := hn.2.1
    exact (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).2
  refine ⟨Ω, T, fun _ => rfl, ?_, hmod.congr' heq.symm⟩
  filter_upwards [hB, hKpre] with n hn hkn
  obtain ⟨hconn, ⟨ρ, hρ, hρ1, hm⟩, hbase, hcurve, _⟩ := hn
  refine ⟨hconn.image _ (N.holomorphic _).continuous.continuousOn,
    ⟨ρ, hρ, hρ1, (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).1⟩,
    ?_, ⟨F.orbit z _, hbase, N.base_one _⟩, ?_, hkn⟩
  · rintro w ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩
  · rintro w ⟨s, rfl⟩
    refine ⟨(P.cover (n + A.cutoff)).projection (C.realLift n s), hcurve (mem_range_self s), ?_⟩
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rw [realLift_coordinate] at h
    exact h.symm
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

