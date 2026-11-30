module
public import MCWDClassification.CoverMetric
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section
open Set Function
open scoped Manifold ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Extended hyperbolic path length: total metric variation along the
unit-interval parametrisation. Nonrectifiable paths have infinite length. -/
def hyperbolicPathLength (p : DiscCover M) {x y : M} (γ : Path x y) : ℝ≥0∞ :=
  letI := coverMetricSpace p
  eVariationOn γ Set.univ

/--Source: source/MCWD.pdf.                    
                                                                        
                                                                         
                                                                 -/
def injectivityRadius (p : DiscCover M) (x : M) : ℝ≥0∞ :=
  ⨅ γ : {γ : Path x x // ¬ γ.Homotopic (Path.refl x)}, hyperbolicPathLength p γ.val / 2

/-- The simply connected convention follows from the loop definition. -/
theorem injectivityRadius_eq_top_of_simplyConnected (p : DiscCover M)
    [SimplyConnectedSpace M] (x : M) : injectivityRadius p x = ⊤ := by
  let : IsEmpty {γ : Path x x // ¬ γ.Homotopic (Path.refl x)} :=
    ⟨fun γ => γ.property (SimplyConnectedSpace.paths_homotopic γ.val (Path.refl x))⟩
  unfold injectivityRadius
  simp

/-- The direct upper-bound step in the proof of Lemma 2.11. -/
theorem injectivityRadius_le_loop (p : DiscCover M) {x : M} (γ : Path x x)
    (hγ : ¬ γ.Homotopic (Path.refl x)) :
    injectivityRadius p x ≤ hyperbolicPathLength p γ / 2 := by
  unfold injectivityRadius
  exact iInf_le
    (fun η : {η : Path x x // ¬ η.Homotopic (Path.refl x)} => hyperbolicPathLength p η.val / 2)
    ⟨γ, hγ⟩

end MCWDClassification
