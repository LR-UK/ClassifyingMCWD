module
public import MCWDClassification.Prop52PlaneEnclosingAnnuli

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.Prop52NormalizedPlaneData
variable {F : HyperbolicSystem} {z : F.U 0}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D)

/-- The actual open plane domain, rather than an abstract conformal model. -/
def planeDomain (n : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨range (N.embedding n), (N.open_embedding n).isOpen_range⟩

def planeHomeomorph (n : ℕ) : F.U n ≃ₜ N.planeDomain n :=
  (N.open_embedding n).isEmbedding.toHomeomorph

@[simp] theorem planeHomeomorph_coe (n : ℕ) (x : F.U n) :
    (N.planeHomeomorph n x : ℂ) = N.embedding n x := rfl

/-- Holomorphicity of the actual plane-domain identification in both directions. -/
theorem planeHomeomorph_holomorphic (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (N.planeHomeomorph n) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (N.planeHomeomorph n).symm := by
  let E := N.planeHomeomorph n
  have he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := by
    apply mdifferentiable_lift (mdifferentiable_subtype_val (N.planeDomain n))
      (N.planeDomain n).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph E.continuous
    exact N.holomorphic n
  refine ⟨he, ?_⟩
  apply mdifferentiable_lift he E.isLocalHomeomorph E.symm.continuous
  have hid : E ∘ E.symm = id := funext E.apply_symm_apply
  rw [hid]
  exact mdifferentiable_id

/-- The actual universal disc cover transported to the manuscript plane domain. -/
def planeDiscCover (n : ℕ) (p : DiscCover (F.U n)) : DiscCover (N.planeDomain n) where
  projection := N.planeHomeomorph n ∘ p.projection
  holomorphic := (N.planeHomeomorph_holomorphic n).1.comp p.holomorphic
  covering := p.covering.homeomorph_comp (N.planeHomeomorph n)
  surjective := (N.planeHomeomorph n).surjective.comp p.surjective

@[simp] theorem planeDiscCover_projection (n : ℕ) (p : DiscCover (F.U n)) (a : unitDisc) :
    ((N.planeDiscCover n p).projection a : ℂ) = N.embedding n (p.projection a) := rfl
end MCWDClassification.Prop52NormalizedPlaneData

namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The constructed FULL strip/half-plane as an actual open complex domain. -/
def fullCoordinateDomain (C : Prop52FullCoordinateData A) (n : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨(C.planeChart n).target, (C.planeChart n).open_target⟩

def fullCoordinateHomeomorph (C : Prop52FullCoordinateData A) (n : ℕ) :
    unitDisc ≃ₜ C.fullCoordinateDomain n :=
  (C.planeChart n).homeomorphOfImageSubsetSource (by rw [C.planeChart_source]; exact subset_rfl)
    (by
      change (C.planeChart n) '' ball (0 : ℂ) 1 = (C.planeChart n).target
      rw [← C.planeChart_source]
      exact (C.planeChart n).image_source_eq_target)

@[simp] theorem fullCoordinateHomeomorph_coe (C : Prop52FullCoordinateData A) (n : ℕ) (a : unitDisc) :
    (C.fullCoordinateHomeomorph n a : ℂ) = C.coordinate n a := by
  change C.planeChart n a = C.coordinate n a
  exact C.planeChart_apply n a

/-- The actual full-coordinate covering map, with actual plane-domain codomain. -/
def fullCoordinateProjection (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    C.fullCoordinateDomain n → N.planeDomain (n + A.cutoff) :=
  (N.planeDiscCover (n + A.cutoff) (P.cover (n + A.cutoff))).projection ∘
    (C.fullCoordinateHomeomorph n).symm

/-- The typed covering projection agrees exactly with the manuscript's actual
strip-coordinate universal cover, including its SAME normalization. -/
theorem fullCoordinateProjection_coe (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (ζ : C.fullCoordinateDomain n) :
    (C.fullCoordinateProjection N n ζ : ℂ) = C.projectedCoordinate N n ζ := by
  let a := (C.fullCoordinateHomeomorph n).symm ζ
  have heq : C.coordinate n a = (ζ : ℂ) := by
    have h := congrArg (fun w : C.fullCoordinateDomain n => (w : ℂ))
      ((C.fullCoordinateHomeomorph n).apply_symm_apply ζ)
    simpa only [fullCoordinateHomeomorph_coe] using h
  change N.embedding (n + A.cutoff) ((P.cover (n + A.cutoff)).projection a) = _
  rw [← heq]
  exact (C.projectedCoordinate_at_disc N n a).symm

/-- Covering and simply connectedness are proved for the actual full strip or
half-plane. They are not assumptions on the later round-annulus preimage. -/
theorem fullCoordinateProjection_universal (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    IsCoveringMap (C.fullCoordinateProjection N n) ∧
      Surjective (C.fullCoordinateProjection N n) ∧
      SimplyConnectedSpace (C.fullCoordinateDomain n) := by
  let p := N.planeDiscCover (n + A.cutoff) (P.cover (n + A.cutoff))
  have hcov := p.covering.comp_homeomorph (C.fullCoordinateHomeomorph n).symm
  have hsur := p.surjective.comp (C.fullCoordinateHomeomorph n).symm.surjective
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  exact ⟨hcov, hsur, (C.fullCoordinateHomeomorph n).symm.toHomotopyEquiv.simplyConnectedSpace⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

