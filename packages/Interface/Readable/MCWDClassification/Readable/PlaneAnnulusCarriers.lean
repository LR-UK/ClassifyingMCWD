module
public import DefinitionSections.SurfaceConformalModels
public import MCWDClassification.Readable.PlaneOrbitGeometry
public import MCWDClassification.ReadableAnnulusModulusTransport

/-! # Flattening open subsets of plane domains

These implementation adapters identify an open subset of an open plane domain
with the same open subset of ℂ, preserving its conformal and covering data.
-/
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal
namespace MCWDClassificationPalomar.Implementation

def ambientOpen (U : Opens ℂ) (A : Opens U) : Opens ℂ :=
  ⟨Subtype.val '' (A : Set U), U.isOpenEmbedding'.isOpenMap _ A.isOpen⟩

def ambientOpenHomeomorph (U : Opens ℂ) (A : Opens U) : A ≃ₜ ambientOpen U A :=
  Topology.IsEmbedding.subtypeVal.homeomorphImage (A : Set U)

theorem ambientOpenHomeomorph_coe (U : Opens ℂ) (A : Opens U) (x : A) :
    (ambientOpenHomeomorph U A x : ℂ) = ((x : U) : ℂ) := rfl

theorem ambientOpenHomeomorph_holomorphic (U : Opens ℂ) (A : Opens U) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ambientOpenHomeomorph U A) := by
  apply (mdifferentiable_subtypeVal_comp_iff (ambientOpen U A) _).mp
  exact (mdifferentiable_subtype_val U).comp (mdifferentiable_subtype_val A)

theorem ambientOpenHomeomorph_symm_holomorphic (U : Opens ℂ) (A : Opens U) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ambientOpenHomeomorph U A).symm := by
  apply (mdifferentiable_subtypeVal_comp_iff A _).mp
  apply (mdifferentiable_subtypeVal_comp_iff U _).mp
  have heq : (Subtype.val : U → ℂ) ∘ (Subtype.val : A → U) ∘
      (ambientOpenHomeomorph U A).symm = (Subtype.val : ambientOpen U A → ℂ) := by
    funext x
    exact congrArg Subtype.val ((ambientOpenHomeomorph U A).apply_symm_apply x)
  rw [heq]
  exact mdifferentiable_subtype_val (ambientOpen U A)

theorem ambientOpen_annulusModulus_le (U : Opens ℂ) (A : Opens U) :
    surfaceAnnulusModulus A ≤ surfaceAnnulusModulus (ambientOpen U A) :=
  MCWDClassificationPalomar.annulusModulus_le_of_holomorphic_homeomorph (ambientOpenHomeomorph U A)
    (ambientOpenHomeomorph_holomorphic U A) (ambientOpenHomeomorph_symm_holomorphic U A)

theorem ambientOpen_covering (U : Opens ℂ) (A : Opens U) (f : ℂ → ℂ)
    (h : IsCoveringMap (Set.rangeFactorization (fun x : A => f (x : U)))) :
    IsCoveringMap (Set.rangeFactorization (fun x : ambientOpen U A => f x)) := by
  let e := ambientOpenHomeomorph U A
  have hr : range (fun x : A => f (x : U)) =
      range (fun x : ambientOpen U A => f x) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨e.symm x, ?_⟩
      exact congrArg f (congrArg Subtype.val (e.apply_symm_apply x))
  have hc := (h.comp_homeomorph e.symm).homeomorph_comp (Homeomorph.setCongr hr)
  convert hc using 1
  funext x
  apply Subtype.ext
  exact (congrArg f (congrArg Subtype.val (e.apply_symm_apply x))).symm

end MCWDClassificationPalomar.Implementation
