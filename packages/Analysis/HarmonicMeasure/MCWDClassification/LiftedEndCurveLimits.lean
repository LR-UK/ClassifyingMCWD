module
public import MCWDClassification.EscapingCurveEnds
public import MCWDClassification.ProperLeafCoveringFibres
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.SurfaceEnd
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous lift of a curve approaching an end determines a source
end mapping to that end. Escape uses the compact image of each source
compact set; properness is used for the action on ends. -/
theorem exists_end_of_lifted_curve
    (f : X → Y) (hf : IsProperMap f) (γ : C(ℝ, Y)) (δ : C(ℝ, X))
    (hδ : f ∘ δ = γ) (d : SurfaceEnd Y) (hγ : TendsToEnd γ d) :
    ∃ e : SurfaceEnd X, TendsToEnd δ e ∧ e.map f hf = d := by
  have hesc : ∀ K, IsCompact K → ∀ᶠ t in atTop, δ t ∉ K := by
    intro K hK
    filter_upwards [hγ.escapes (f '' K) (hK.image hf.continuous)] with t ht
    intro hx
    apply ht
    exact ⟨δ t, hx, congrFun hδ t⟩
  obtain ⟨e, he, _⟩ := existsUnique_end_of_escaping_curve δ hesc
  refine ⟨e, he, ?_⟩
  have hm := he.map f hf
  rw [hδ] at hm
  exact hm.unique hγ

/-- A lifted curve transfers the target scalar boundary limit back to a
source end, using the paper's functional relation. -/
theorem hasCurveLimit_preimage_of_lift
    {Z : Type*} (f : X → Y) (hf : IsProperMap f) (u : X → Z) (v : Y → Z)
    (hrec : ∀ x, u x = v (f x)) (l : Filter Z)
    (γ : C(ℝ, Y)) (δ : C(ℝ, X)) (hδ : f ∘ δ = γ)
    (d : SurfaceEnd Y) (hγ : TendsToEnd γ d) (hl : Tendsto (v ∘ γ) atTop l) :
    ∃ e : SurfaceEnd X, e.map f hf = d ∧ HasCurveLimit e u l := by
  obtain ⟨e, he, hed⟩ := exists_end_of_lifted_curve f hf γ δ hδ d hγ
  refine ⟨e, hed, δ, he, ?_⟩
  have heq : u ∘ δ = v ∘ γ := funext (fun t => (hrec (δ t)).trans
    (congrArg v (congrFun hδ t)))
  rw [heq]
  exact hl

/-- The reverse boundary-image inclusion for proper coverings, where the
continuous lift is supplied by the covering theorem. This does not assert
that every proper holomorphic map is a covering. -/
theorem hasCurveLimit_preimage_of_covering
    [Nonempty X] [PreconnectedSpace Y] {Z : Type*}
    (f : X → Y) (hf : IsProperMap f) (hc : IsCoveringMap f)
    (u : X → Z) (v : Y → Z) (hrec : ∀ x, u x = v (f x))
    (l : Filter Z) (d : SurfaceEnd Y) (hd : HasCurveLimit d v l) :
    ∃ e : SurfaceEnd X, e.map f hf = d ∧ HasCurveLimit e u l := by
  obtain ⟨γ, hγ, hl⟩ := hd
  obtain ⟨a, ha⟩ := surjective_of_proper_localHomeomorph f hf hc.isLocalHomeomorph (γ 0)
  obtain ⟨δ, ⟨_, hδ⟩, _⟩ := hc.existsUnique_continuousMap_lifts γ 0 a ha
  exact hasCurveLimit_preimage_of_lift f hf u v hrec l γ δ hδ d hγ hl

end MCWDClassification.SurfaceEnd
