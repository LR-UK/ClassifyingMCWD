module
public import MCWDClassification.Prop52ActualMarkedAnnuli
public import BoundedWanderingDomains.Surfaces.HolomorphicLifting

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Transport of a conformal annulus model through an actual biholomorphic
homeomorphism. This is used only for the manuscript's plane embedding. -/
theorem prop52_conformal_annulus_model_transport
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    (E : M ≃ₜ N) (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E)
    (hEi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm)
    (ρ : ℝ) (hmodel : HasConformalRoundAnnulusModel M ρ) :
    HasConformalRoundAnnulusModel N ρ := by
  obtain ⟨e, hes, het, he, hei⟩ := hmodel
  let q := E.symm.toOpenPartialHomeomorph.trans e
  have hqs : q.source = univ := by
    simp only [q, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, hes, preimage_univ, inter_self]
  have hqt : q.target = e.target := by
    simp only [q, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have hq : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q q.source := by
    rw [hqs]
    change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e ∘ E.symm) univ
    exact he.comp hEi.mdifferentiableOn (by rw [hes]; exact mapsTo_univ _ _)
  have hqi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q.symm q.target := by
    rw [hqt]
    change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (E ∘ e.symm) e.target
    exact hE.comp_mdifferentiableOn hei
  exact ⟨q, hqs, hqt.trans het, hq, hqi⟩

namespace Prop52NormalizedPlaneData
variable {F : HyperbolicSystem} {z : F.U 0}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D)

/-- The actual image of an open surface region under the SAME plane embedding. -/
def imageRegion (n : ℕ) (B : TopologicalSpace.Opens (F.U n)) : TopologicalSpace.Opens ℂ :=
  ⟨N.embedding n '' (B : Set (F.U n)), (N.open_embedding n).isOpenMap _ B.isOpen⟩

/-- The actual embedding identifies each open surface region with its plane image. -/
def imageRegionHomeomorph (n : ℕ) (B : TopologicalSpace.Opens (F.U n)) : B ≃ₜ N.imageRegion n B :=
  (N.open_embedding n).isEmbedding.homeomorphImage (B : Set (F.U n))

@[simp] theorem imageRegionHomeomorph_coe (n : ℕ) (B : TopologicalSpace.Opens (F.U n)) (x : B) :
    (N.imageRegionHomeomorph n B x : ℂ) = N.embedding n x := rfl

/-- Both holomorphic directions are derived from the actual open embedding;
no conformal inverse is supplied as an extra source hypothesis. -/
theorem imageRegionHomeomorph_holomorphic (n : ℕ) (B : TopologicalSpace.Opens (F.U n)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (N.imageRegionHomeomorph n B) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (N.imageRegionHomeomorph n B).symm := by
  let E := N.imageRegionHomeomorph n B
  have he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := by
    apply mdifferentiable_lift (mdifferentiable_subtype_val (N.imageRegion n B))
      (N.imageRegion n B).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph E.continuous
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : B => N.embedding n x)
    exact (N.holomorphic n).comp (mdifferentiable_subtype_val B)
  refine ⟨he, ?_⟩
  apply mdifferentiable_lift he E.isLocalHomeomorph E.symm.continuous
  have hid : E ∘ E.symm = id := funext E.apply_symm_apply
  rw [hid]
  exact mdifferentiable_id

/-- The actual plane image has the SAME conformal annulus modulus. -/
theorem imageRegion_model_and_modulus (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : HasConformalRoundAnnulusModel B ρ) :
    HasConformalRoundAnnulusModel (N.imageRegion n B) ρ ∧
      conformalAnnulusModulus (N.imageRegion n B) = conformalAnnulusModulus B := by
  have hE := N.imageRegionHomeomorph_holomorphic n B
  have hmodel := prop52_conformal_annulus_model_transport (N.imageRegionHomeomorph n B)
    hE.1 hE.2 ρ hm
  exact ⟨hmodel, (conformalAnnulusModulus_eq_of_model ρ hρ.le hρ1 hmodel).trans
    (conformalAnnulusModulus_eq_of_model ρ hρ.le hρ1 hm).symm⟩
end Prop52NormalizedPlaneData

namespace PreferredDiscLift.Prop52FullCoordinateData
/-- Actual open annuli in the manuscript's plane domains contain1 and the
SAME real fundamental curves, with conformal modulus tending to infinity.
These are the enclosing annuli, before extraction of centred ROUND annuli. -/
theorem exists_actual_plane_enclosing_annuli
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) :
    ∃ Ω : ℕ → TopologicalSpace.Opens ℂ,
      (∀ᶠ n in atTop, IsConnected (Ω n : Set ℂ) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (Ω n) ρ) ∧
        (Ω n : Set ℂ) ⊆ range (N.embedding (n + A.cutoff)) ∧ (1 : ℂ) ∈ Ω n ∧
        range (fun s : ℝ => C.projectedCoordinate N n (s : ℂ)) ⊆ Ω n) ∧
      Tendsto (fun n => conformalAnnulusModulus (Ω n)) atTop (𝓝 ⊤) := by
  obtain ⟨B, hB, hmod⟩ := C.exists_actual_enclosing_annuli hc u hu
  let Ω n := N.imageRegion (n + A.cutoff) (B n)
  have heq : (fun n => conformalAnnulusModulus (Ω n)) =ᶠ[atTop]
      (fun n => conformalAnnulusModulus (B n)) := by
    filter_upwards [hB] with n hn
    obtain ⟨ρ, hρ, hρ1, hm⟩ := hn.2.1
    exact (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).2
  refine ⟨Ω, ?_, hmod.congr' heq.symm⟩
  filter_upwards [hB] with n hn
  obtain ⟨hconn, ⟨ρ, hρ, hρ1, hm⟩, hbase, hcurve⟩ := hn
  refine ⟨hconn.image _ (N.holomorphic _).continuous.continuousOn,
    ⟨ρ, hρ, hρ1, (N.imageRegion_model_and_modulus _ _ ρ hρ hρ1 hm).1⟩,
    ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y, rfl⟩
  · exact ⟨F.orbit z _, hbase, N.base_one _⟩
  · rintro x ⟨s, rfl⟩
    refine ⟨(P.cover (n + A.cutoff)).projection (C.realLift n s), hcurve (mem_range_self s), ?_⟩
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rw [realLift_coordinate] at h
    exact h.symm
end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification

