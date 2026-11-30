module
public import Mathlib
public import DefinitionSections.PathCover

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section02. Source: source/MCWD.pdf. -/

section
namespace ComplexDynamics
open Function Filter Set Metric

open scoped Topology Uniformity

abbrev RiemannSphere := OnePoint ℂ
end ComplexDynamics
end

section
namespace ComplexDynamics
open Function Filter Set Metric

open scoped Topology Uniformity

instance riemannSphereUniformSpace : UniformSpace RiemannSphere :=
  uniformSpaceOfCompactR1
end ComplexDynamics
end

section
namespace RiemannDynamics
open OnePoint Topology TopologicalSpace Metric

open scoped Manifold ContDiff

def unitDiscOpens : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric Topology Filter TopologicalSpace

open scoped Manifold ContDiff unitInterval
variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
def IsHyperbolic : Prop :=
  ∀ x₀ : X, Nonempty (PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥unitDiscOpens)
end RiemannDynamics
end
open Set Function Metric
open scoped Manifold ContDiff
namespace AreaDeficit.Surfaces
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) ω M] [ConnectedSpace M]

                                                                                        
theorem nonempty_discCover_of_isHyperbolic (h : RiemannDynamics.IsHyperbolic M) :
    Nonempty (DiscCover M) := by
  classical
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨e⟩ := h x₀
  refine ⟨{ projection := RiemannDynamics.pathCoverProj x₀ ∘ e.symm
            holomorphic := ?_
            covering := ?_
            surjective := ?_ }⟩
  · exact ((RiemannDynamics.contMDiff_pathCoverProj x₀).mdifferentiable (by simp)).comp
      (e.symm.mdifferentiable (by simp))
  · exact (RiemannDynamics.pathCoverProj_isCoveringMap x₀).comp_homeomorph e.symm.toHomeomorph
  · intro y
    let w : RiemannDynamics.PathCover x₀ :=
      ⟨y,Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩
    refine ⟨e w,?_⟩
    change RiemannDynamics.pathCoverProj x₀ (e.symm (e w)) = y
    rw [e.symm_apply_apply]
    rfl
end AreaDeficit.Surfaces

section
namespace MCWDClassification
open Set Function

open scoped Manifold ContDiff

structure HyperbolicSystem where
  U : ℕ → Type
  [topology : (n : ℕ) → TopologicalSpace (U n)]
  [charts : (n : ℕ) → ChartedSpace ℂ (U n)]
  [analytic : (n : ℕ) → IsManifold 𝓘(ℂ) ω (U n)]
  [hausdorff : (n : ℕ) → T2Space (U n)]
  [secondCountable : (n : ℕ) → SecondCountableTopology (U n)]
  [connected : ∀ n, ConnectedSpace (U n)]
  hyperbolic : ∀ n, RiemannDynamics.IsHyperbolic (U n)
  map : ∀ n, U n → U (n + 1)
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (map n)
  nonconstant : ∀ n, ¬ ∃ c : U (n + 1), ∀ z, map n z = c
end MCWDClassification
end

attribute [instance] MCWDClassification.HyperbolicSystem.topology
 MCWDClassification.HyperbolicSystem.charts MCWDClassification.HyperbolicSystem.analytic
 MCWDClassification.HyperbolicSystem.hausdorff MCWDClassification.HyperbolicSystem.secondCountable
 MCWDClassification.HyperbolicSystem.connected

section
namespace MCWDClassification.HyperbolicSystem
open Set Function

open scoped Manifold ContDiff

def orbit (F : HyperbolicSystem) (z : F.U 0) : (n : ℕ) → F.U n
  | 0 => z
  | n + 1 => F.map n (F.orbit z n)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Function

open scoped Manifold ContDiff

def iterate (F : HyperbolicSystem) (n : ℕ) : (k : ℕ) → F.U n → F.U (n + k)
  | 0 => id
  | k + 1 => F.map (n + k) ∘ F.iterate n k
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Function

open scoped Manifold ContDiff

def discCover (F : HyperbolicSystem) (n : ℕ) : AreaDeficit.Surfaces.DiscCover (F.U n) :=
  Classical.choice (AreaDeficit.Surfaces.nonempty_discCover_of_isHyperbolic (F.hyperbolic n))
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology BigOperators

def distortion (F : HyperbolicSystem) (n : ℕ) (z : F.U 0) : ℝ :=
  hyperbolicDistortion (F.discCover n) (F.discCover (n + 1)) (F.map n) (F.orbit z n)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification.HyperbolicSystem
open Set Filter

open scoped Topology BigOperators

def orbitDistance (F : HyperbolicSystem) (n : ℕ) (z w : F.U 0) : ℝ :=
  coverDistance (F.discCover n) (F.orbit z n) (F.orbit w n)
end MCWDClassification.HyperbolicSystem
end

section
namespace MCWDClassification
open Set Function

open scoped Manifold

open AreaDeficit.Surfaces

def discAutomorphismSubgroup : Subgroup (unitDisc ≃ₜ unitDisc) where
  carrier := {e | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e : unitDisc → unitDisc) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e.symm : unitDisc → unitDisc)}
  one_mem' := ⟨mdifferentiable_id, mdifferentiable_id⟩
  mul_mem' := by
    intro e f he hf
    exact ⟨he.1.comp hf.1, hf.2.comp he.2⟩
  inv_mem' := by
    intro e he
    exact ⟨he.2, he.1⟩
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

open scoped Manifold

open AreaDeficit.Surfaces

abbrev DiscAut := ↥discAutomorphismSubgroup
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

open scoped Manifold

open AreaDeficit.Surfaces

def discDeckGroup {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) : Subgroup DiscAut where
  carrier := {e | ∀ z, p.projection (e.val z) = p.projection z}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro e f he hf z
    exact (he (f.val z)).trans (hf z)
  inv_mem' := by
    intro e he z
    have h := he (e.val.symm z)
    change p.projection (e.val.symm z) = p.projection z
    simpa only [Homeomorph.apply_symm_apply] using h.symm
end MCWDClassification
end
namespace MCWDClassification
open AreaDeficit.Surfaces

def discAutForward (e : DiscAut) : C(unitDisc, unitDisc) := ⟨e.val, e.val.continuous⟩
def discAutInverse (e : DiscAut) : C(unitDisc, unitDisc) := ⟨e.val.symm, e.val.symm.continuous⟩

                                                                      
def discAutMaps (e : DiscAut) : C(unitDisc, unitDisc) × C(unitDisc, unitDisc) :=
  (discAutForward e, discAutInverse e)

                                                                       
                                                                             
instance discAutTopology : TopologicalSpace DiscAut :=
  TopologicalSpace.induced discAutMaps inferInstance

theorem discAutMaps_isInducing : IsInducing discAutMaps := ⟨rfl⟩

theorem discAutMaps_isEmbedding : IsEmbedding discAutMaps := by
  refine ⟨discAutMaps_isInducing, ?_⟩
  intro e f h
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  exact congrArg (fun p : C(unitDisc, unitDisc) × C(unitDisc, unitDisc) => p.1 z) h

instance : T2Space DiscAut := discAutMaps_isEmbedding.t2Space

theorem continuous_discAut_forward :
    Continuous (fun e : DiscAut => discAutForward e) :=
  continuous_fst.comp discAutMaps_isInducing.continuous

theorem continuous_discAut_inverse :
    Continuous (fun e : DiscAut => discAutInverse e) :=
  continuous_snd.comp discAutMaps_isInducing.continuous

instance discAutDomainLocallyCompact : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace

instance : IsTopologicalGroup DiscAut where
  continuous_mul := by
    apply discAutMaps_isInducing.continuous_iff.mpr
    exact ((continuous_discAut_forward.comp continuous_fst).compCM
      (continuous_discAut_forward.comp continuous_snd)).prodMk
      ((continuous_discAut_inverse.comp continuous_snd).compCM
        (continuous_discAut_inverse.comp continuous_fst))
  continuous_inv := by
    apply discAutMaps_isInducing.continuous_iff.mpr
    exact continuous_discAut_inverse.prodMk continuous_discAut_forward
end MCWDClassification

section
namespace MCWDClassification
open Set Function Topology TopologicalSpace

open scoped OnePoint
variable {X : Type*} [TopologicalSpace X]
abbrev ClosedSetCompactification (X : Type*) [TopologicalSpace X] :=
  {K : Compacts (OnePoint X) // (∞ : OnePoint X) ∈ K}
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Topology TopologicalSpace

open scoped OnePoint
variable {X : Type*} [TopologicalSpace X]
def compactifyClosedSet (F : Closeds X) : ClosedSetCompactification X := by
  let S : Set (OnePoint X) := insert (∞ : OnePoint X) ((↑) '' (F : Set X))
  have hS : IsClosed S := by
    apply (OnePoint.isClosed_iff_of_mem (show (∞ : OnePoint X) ∈ S from mem_insert _ _)).mpr
    convert F.isClosed using 1
    ext x
    simp [S]
  exact ⟨⟨S, hS.isCompact⟩, mem_insert _ _⟩
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Topology TopologicalSpace Filter
variable {G : Type*} [Group G] [TopologicalSpace G]
def closedSubgroupClosedSet (H : ClosedSubgroup G) : Closeds G := ⟨H, H.isClosed'⟩
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Topology TopologicalSpace Filter
variable {G : Type*} [Group G] [TopologicalSpace G]
def compactifyClosedSubgroup (H : ClosedSubgroup G) : ClosedSetCompactification G :=
  compactifyClosedSet (closedSubgroupClosedSet H)
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function Topology TopologicalSpace Filter
variable {G : Type} [Group G] [TopologicalSpace G]
instance closedSubgroupGeometricTopology : TopologicalSpace (ClosedSubgroup G) :=
  TopologicalSpace.induced compactifyClosedSubgroup inferInstance
end MCWDClassification
end

section
namespace MCWDClassification
open Set Filter Function

open scoped Topology

def EventuallyGeometricallyConverges {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (D : Set X) : Prop :=
  (∀ (k : ℕ → ℕ), StrictMono k → ∀ (x : ℕ → X) (a : X),
    (∀ n, x n ∈ C (k n)) → Tendsto x atTop (𝓝 a) → a ∈ D) ∧
  (∀ a ∈ D, ∃ x : ℕ → X, (∀ᶠ n in atTop, x n ∈ C n) ∧ Tendsto x atTop (𝓝 a))
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

def IsFuchsian (H : ClosedSubgroup DiscAut) : Prop := DiscreteTopology H
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

def IsTorsionFreeSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : H, g ≠ 1 → ¬ IsOfFinOrder g
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

def IsTorsionFreeFuchsian (H : ClosedSubgroup DiscAut) : Prop :=
  IsFuchsian H ∧ IsTorsionFreeSubgroup H.toSubgroup
end MCWDClassification
end

section
namespace MCWDClassification
open Set Metric

open AreaDeficit.Surfaces

def translationHalfPlane : Set ℂ := {z | 0 < z.im}
end MCWDClassification
end

section
namespace MCWDClassification
open Set Metric

open AreaDeficit.Surfaces

def translationStrip (height : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < height}
end MCWDClassification
end

section
namespace MCWDClassification
open Set Metric

open AreaDeficit.Surfaces

def ConformallyConjugateToTranslations (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) : Prop :=
  ∃ φ ψ : ℂ → ℂ,
    AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ ψ Ω ∧
    MapsTo φ (ball (0 : ℂ) 1) Ω ∧ MapsTo ψ Ω (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z) ∧
    (∀ z ∈ Ω, φ (ψ z) = z) ∧
    (∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ ∈ H, ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

open scoped Manifold

open AreaDeficit.Surfaces

structure PreferredDiscLift (F : HyperbolicSystem) (z : F.U 0) where
  cover : (n : ℕ) → DiscCover (F.U n)
  map : ℕ → unitDisc → unitDisc
  cover_zero : ∀ n, (cover n).projection discZero = F.orbit z n
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (map n)
  nonconstant : ∀ n, ¬ ∃ c : unitDisc, ∀ u, map n u = c
  map_zero : ∀ n, map n discZero = discZero
  intertwines : ∀ n, F.map n ∘ (cover n).projection = (cover (n + 1)).projection ∘ map n
  derivative_eq : ∀ n, deriv (planeExtension (fun u => (map n u : ℂ))) 0 =
    (F.distortion n z : ℂ)
  derivative_norm : ∀ n, ‖deriv (planeExtension (fun u => (map n u : ℂ))) 0‖ =
    F.distortion n z
  positive_at_regular : ∀ n,
    deriv ((chartAt ℂ (F.map n (F.orbit z n))) ∘ F.map n ∘
      (chartAt ℂ (F.orbit z n)).symm) ((chartAt ℂ (F.orbit z n)) (F.orbit z n)) ≠ 0 →
        0 < (deriv (planeExtension (fun u => (map n u : ℂ))) 0).re
end MCWDClassification
end

section
namespace MCWDClassification
open Set Function

open scoped Manifold

open AreaDeficit.Surfaces

def liftedDiscIterate (g : ℕ → unitDisc → unitDisc) (k : ℕ) :
    ℕ → unitDisc → unitDisc
  | 0 => id
  | n + 1 => g (k + n) ∘ liftedDiscIterate g k n
end MCWDClassification
end
namespace MCWDClassification
open RiemannDynamics AreaDeficit.Surfaces

                                                                         
                                                                            
                                                                          
theorem exists_pathCover_projection_diffeomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] (x₀ : X) :
    ∃ E : PathCover x₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X,
      ∀ u, E u = pathCoverProj x₀ u := by
  have hb : Bijective (pathCoverProj x₀) := by
    constructor
    · rintro ⟨x, c⟩ ⟨y, d⟩ h
      change x = y at h
      subst y
      have hcd : c = d := Subsingleton.elim _ _
      subst d
      rfl
    · intro x
      exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)⟩, rfl⟩
  let E : PathCover x₀ ≃ₜ X :=
    (Equiv.ofBijective (pathCoverProj x₀) hb).toHomeomorphOfContinuousOpen
      (contMDiff_pathCoverProj x₀).continuous (pathCoverProj_isCoveringMap x₀).isOpenMap
  have hp (x : X) : pathCoverProj x₀ (E.symm x) = x := E.apply_symm_apply x
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E.symm := by
    intro x
    obtain ⟨e, he, f, hf, hpc, hx, hmap, hcomm⟩ :=
      exists_charts_pathCoverProj_comm x₀ (E.symm x)
    rw [hp] at hx
    have htarget : f x ∈ e.target := by
      rw [← hp x, hcomm (E.symm x) hpc]
      exact e.map_source hpc
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => e.symm (f y)) x :=
      (contMDiffAt_symm_of_mem_maximalAtlas he htarget).comp x
        (contMDiffAt_of_mem_maximalAtlas hf hx)
    apply hs.congr_of_eventuallyEq
    apply Filter.eventuallyEq_of_mem ((e.open_source.preimage E.symm.continuous).mem_nhds hpc)
    intro y hy
    have hycomm : f y = e (E.symm y) := by
      simpa only [hp] using hcomm (E.symm y) hy
    change E.symm y = e.symm (f y)
    rw [hycomm]
    exact (e.left_inv hy).symm
  refine ⟨{ toEquiv := E.toEquiv, contMDiff_toFun := contMDiff_pathCoverProj x₀, contMDiff_invFun := hi }, fun _ => rfl⟩

                                                                            
theorem unitDisc_isHyperbolic : RiemannDynamics.IsHyperbolic unitDisc := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  intro x₀
  obtain ⟨E, _⟩ := exists_pathCover_projection_diffeomorph x₀
  exact ⟨E⟩

end MCWDClassification
section
namespace MCWDClassification.PreferredDiscLift
open Set Function

open scoped Manifold ContDiff

open AreaDeficit.Surfaces
variable {F : HyperbolicSystem} {z : F.U 0}
def toSystem (L : PreferredDiscLift F z) : HyperbolicSystem where
  U := fun _ => unitDisc
  topology := fun _ => inferInstance
  charts := fun _ => inferInstance
  analytic := fun _ => inferInstance
  hausdorff := fun _ => inferInstance
  secondCountable := fun _ => inferInstance
  connected := fun _ => by
    let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
    infer_instance
  hyperbolic := fun _ => unitDisc_isHyperbolic
  map := L.map
  holomorphic := L.holomorphic
  nonconstant := L.nonconstant
end MCWDClassification.PreferredDiscLift
end

section
namespace FunctionTheory
open Set Filter

open scoped Topology OnePoint

noncomputable def meromorphicSphereValue (f : ℂ → ℂ) (z : ℂ) : OnePoint ℂ := by
  classical
  exact if AnalyticAt ℂ f z then (f z : OnePoint ℂ) else ∞
end FunctionTheory
end
