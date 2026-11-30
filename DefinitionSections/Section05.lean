module
public import Mathlib
public import DefinitionSections.Section04

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for Section05. Source: source/MCWD.pdf. -/

section
namespace RiemannDynamics
open MeasureTheory Filter Metric Topology

open scoped Real Topology

def SubharmonicOn (f : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ContinuousOn f U ∧ ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ U →
    f c ≤ Real.circleAverage f c r
end RiemannDynamics
end



section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
def MSubharmonicAt (v : M → ℝ) (x : M) : Prop :=
  ∃ r > 0, ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
    SubharmonicOn (v ∘ (chartAt ℂ x).symm) (ball (chartAt ℂ x x) r)
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
def MSubharmonicOn (v : M → ℝ) (s : Set M) : Prop := ∀ x ∈ s, MSubharmonicAt v x
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
noncomputable def poleCoord (p₀ : M) (x : M) : ℂ :=
  chartAt ℂ p₀ x - chartAt ℂ p₀ p₀
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
def greenFamily (p₀ : M) : Set (M → ℝ) :=
  {v | MSubharmonicOn v {p₀}ᶜ ∧ ContinuousOn v {p₀}ᶜ ∧
    (∃ K : Set M, IsCompact K ∧ K ≠ Set.univ ∧ ∀ x ∉ K, v x = 0) ∧
    ∃ C, ∀ᶠ x in 𝓝[≠] p₀, v x + Real.log ‖poleCoord p₀ x‖ ≤ C}
end RiemannDynamics
end

section
namespace RiemannDynamics
open Metric InnerProductSpace Topology Filter TopologicalSpace

open scoped Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
def HasGreenFunction (p₀ : M) : Prop :=
  ∃ x, x ≠ p₀ ∧ BddAbove ((fun v => v x) '' greenFamily p₀)
end RiemannDynamics
end
namespace MCWDClassification

                                                                    
                                                                     
                                                                    
structure SurfaceEnd (X : Type*) [TopologicalSpace X] where
  region : (K : Set X) → IsCompact K → Set X
  component : ∀ K hK, ∃ x ∈ Kᶜ, region K hK = connectedComponentIn Kᶜ x
  nested : ∀ K L hK hL, K ⊆ L → region L hL ⊆ region K hK

namespace SurfaceEnd
variable {X : Type*} [TopologicalSpace X]

 theorem region_nonempty (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    (e.region K hK).Nonempty := by
  obtain ⟨x, hx, he⟩ := e.component K hK
  exact ⟨x, he ▸ mem_connectedComponentIn hx⟩

 theorem region_subset_compl (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    e.region K hK ⊆ Kᶜ := by
  obtain ⟨x, _, he⟩ := e.component K hK
  rw [he]
  exact connectedComponentIn_subset _ _

 theorem region_isConnected (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K) :
    IsConnected (e.region K hK) := by
  obtain ⟨x, hx, he⟩ := e.component K hK
  rw [he]
  exact isConnected_connectedComponentIn_iff.mpr hx

                                                                         
theorem region_eq_component (e : SurfaceEnd X) (K : Set X) (hK : IsCompact K)
    {x : X} (hx : x ∈ e.region K hK) :
    e.region K hK = connectedComponentIn Kᶜ x := by
  obtain ⟨y, _, he⟩ := e.component K hK
  rw [he] at hx ⊢
  exact connectedComponentIn_eq hx

                                                                     
                                        
theorem not_nonempty_of_compact [CompactSpace X] : ¬ Nonempty (SurfaceEnd X) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := e.region_nonempty univ isCompact_univ
  exact (e.region_subset_compl univ isCompact_univ hx) (mem_univ x)

end SurfaceEnd
end MCWDClassification

namespace MCWDClassification.SurfaceEnd
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

                                                                        
                          
def preimagePoint (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) : X :=
  (e.region_nonempty (f ⁻¹' K) (hf.isCompact_preimage hK)).choose

theorem preimagePoint_mem (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) :
    e.preimagePoint f hf K hK ∈ e.region (f ⁻¹' K) (hf.isCompact_preimage hK) :=
  (e.region_nonempty (f ⁻¹' K) (hf.isCompact_preimage hK)).choose_spec

def mapRegion (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) : Set Y :=
  connectedComponentIn Kᶜ (f (e.preimagePoint f hf K hK))

                                                                           
                                                                       
theorem image_subset_mapRegion (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K : Set Y) (hK : IsCompact K) :
    f '' e.region (f ⁻¹' K) (hf.isCompact_preimage hK) ⊆ e.mapRegion f hf K hK := by
  apply ((e.region_isConnected (f ⁻¹' K) (hf.isCompact_preimage hK)).isPreconnected.image
    f hf.continuous.continuousOn).subset_connectedComponentIn
    ⟨e.preimagePoint f hf K hK, e.preimagePoint_mem f hf K hK, rfl⟩
  rintro y ⟨x, hx, rfl⟩
  exact e.region_subset_compl (f ⁻¹' K) (hf.isCompact_preimage hK) hx

theorem mapRegion_nested (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f)
    (K L : Set Y) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L) :
    e.mapRegion f hf L hL ⊆ e.mapRegion f hf K hK := by
  have hx := e.nested (f ⁻¹' K) (f ⁻¹' L) (hf.isCompact_preimage hK)
    (hf.isCompact_preimage hL) (preimage_mono hKL) (e.preimagePoint_mem f hf L hL)
  have hy := e.image_subset_mapRegion f hf K hK
    ⟨e.preimagePoint f hf L hL, hx, rfl⟩
  have he := connectedComponentIn_eq hy
  change connectedComponentIn Lᶜ _ ⊆ connectedComponentIn Kᶜ _
  rw [he]
  exact connectedComponentIn_mono _ (compl_subset_compl.mpr hKL)

                                                                      
                                                                   
def map (e : SurfaceEnd X) (f : X → Y) (hf : IsProperMap f) : SurfaceEnd Y where
  region := e.mapRegion f hf
  component := fun K hK => ⟨f (e.preimagePoint f hf K hK),
    e.region_subset_compl (f ⁻¹' K) (hf.isCompact_preimage hK)
      (e.preimagePoint_mem f hf K hK), rfl⟩
  nested := e.mapRegion_nested f hf

end MCWDClassification.SurfaceEnd
section
namespace MCWDClassification.SurfaceEnd
open Set Metric Filter AreaDeficit.Surfaces

open scoped Topology Manifold

def TendsToEndAlong {A X : Type*} [TopologicalSpace X]
    (γ : A → X) (l : Filter A) (e : SurfaceEnd X) : Prop :=
  ∀ K hK, ∀ᶠ a in l, γ a ∈ e.region K hK
end MCWDClassification.SurfaceEnd
end

section
namespace MCWDClassification
open Set Metric Filter AreaDeficit.Surfaces

open scoped Topology Manifold

def stolzApproach (ζ : ℂ) (C : ℝ) : Filter unitDisc :=
  comap Subtype.val (𝓝 ζ) ⊓ 𝓟 {z | ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖)}
end MCWDClassification
end
