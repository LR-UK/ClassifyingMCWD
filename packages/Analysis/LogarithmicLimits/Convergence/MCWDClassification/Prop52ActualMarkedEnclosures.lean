module
public import MCWDClassification.Prop52PlaneEnclosingAnnuli

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The SAME marked contracting leaf is contained in the actual enclosing
height component, rather than merely homotopic to its real fundamental curve. -/
theorem exists_actual_enclosing_annuli_with_marked_leaf
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)),
      (∀ᶠ n in atTop, IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
        F.orbit z (n + A.cutoff) ∈ B n ∧
        range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ⊆ B n ∧
        (D (n + A.cutoff)).leaf (F.orbit z (n + A.cutoff)) ⊆ B n) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S⟩ :=
    A.prop52_exists_retained_rectangle_around_zero
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  refine ⟨B, ?_, hmod⟩
  filter_upwards [hB] with n hn
  obtain ⟨hconn, hm, hbase, hcurve, hcomponent⟩ := hn
  have hbaseBand : u (n + A.cutoff) (F.orbit z (n + A.cutoff)) ∈ Ioo l r := by
    have hb := hbase
    change F.orbit z (n + A.cutoff) ∈ (B n : Set (F.U (n + A.cutoff))) at hb
    rw [hcomponent] at hb
    exact connectedComponentIn_subset ((u (n + A.cutoff)) ⁻¹' Ioo l r)
      (F.orbit z (n + A.cutoff)) hb
  refine ⟨hconn, hm, hbase, hcurve, ?_⟩
  rw [hcomponent]
  apply ((D (n + A.cutoff)).connected _).isPreconnected.subset_connectedComponentIn
    ((D (n + A.cutoff)).point_mem _)
  intro y hy
  have hy' := hy
  rw [← P.cover_zero (n + A.cutoff), hD] at hy'
  obtain ⟨v, hv, rfl⟩ := hy'
  have hheight := levelComponent_subset (fun b => (c (G (n + A.cutoff) b)).im) discZero hv
  change u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection v) ∈ Ioo l r
  rw [hu, hheight, ← hu, P.cover_zero]
  exact hbaseBand

/-- The source's separation condition(c) now applies to actual enclosing
plane annuli: their bounded complementary side contains0, their region
contains1 and the SAME real fundamental curve, and their moduli diverge.
No round-annulus, orientation or modulus comparison conclusion is assumed. -/
theorem exists_actual_plane_enclosing_annuli_separating_zero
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
    ∃ Ω : ℕ → TopologicalSpace.Opens ℂ,
      (∀ᶠ n in atTop, IsConnected (Ω n : Set ℂ) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (Ω n) ρ) ∧
        (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) ∧ (1 : ℂ) ∈ Ω n ∧
        range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) ⊆ Ω n ∧
        (0 : ℂ) ∈ prop52BoundedSide (Ω n : Set ℂ)) ∧
      Tendsto (fun n => conformalAnnulusModulus (Ω n)) atTop (𝓝 ⊤) := by
  obtain ⟨B, hB, hmod⟩ := C.exists_actual_enclosing_annuli_with_marked_leaf hc u hu D hD
  let Ω n := N.imageRegion (n + A.cutoff) (B n)
  have heq : (fun n => conformalAnnulusModulus (Ω n)) =ᶠ[atTop]
      (fun n => conformalAnnulusModulus (B n)) := by
    filter_upwards [hB] with n hn
    obtain ⟨ρ, hρ, hρ1, hm⟩ := hn.2.1
    exact (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).2
  refine ⟨Ω, ?_, hmod.congr' heq.symm⟩
  have hsep := (tendsto_add_atTop_nat A.cutoff).eventually N.base_separation
  filter_upwards [hB, hsep] with n hn hzero
  obtain ⟨hconn, ⟨ρ, hρ, hρ1, hm⟩, hbase, hcurve, hleaf⟩ := hn
  have hΩrange : (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) := by
    rintro w ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨hconn.image _ (N.holomorphic _).continuous.continuousOn,
    ⟨ρ, hρ, hρ1, (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).1⟩,
    hΩrange, ⟨F.orbit z _, hbase, N.base_one _⟩, ?_, ?_⟩
  · rintro x ⟨s, rfl⟩
    refine ⟨(P.cover (n + A.cutoff)).projection (C.realLift n s), hcurve (mem_range_self s), ?_⟩
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rw [realLift_coordinate] at h
    exact h.symm
  · refine ⟨TauCeti.filledHull_mono (image_mono hleaf) hzero.1, ?_⟩
    exact fun hz => N.zero_not_mem_range _ (hΩrange hz)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

