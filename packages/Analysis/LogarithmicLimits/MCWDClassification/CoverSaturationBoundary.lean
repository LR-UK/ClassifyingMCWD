module
public import MCWDClassification.LocalSaturationBoundary
public import MCWDClassification.CoveringSections

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- A descended level slice in the image of a neighbourhood is precisely
its projected level slice. No injectivity of the projection is required. -/
theorem descended_fibre_inter_image
    {X Y Z : Type*} (p : X → Y) (q : X → Z) (u : Y → Z)
    (hdesc : ∀ a, u (p a) = q a) (V : Set X) (t : Z) :
    {y | u y = t} ∩ (p '' V) = p '' ({a | q a = t} ∩ V) := by
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    exact ⟨a, ⟨(hdesc a).symm.trans hy, ha⟩, rfl⟩
  · rintro ⟨a, ⟨ha, haV⟩, rfl⟩
    exact ⟨(hdesc a).trans ha, ⟨a, haV, rfl⟩⟩

/-- Connected coordinate slices remain connected in a covering image.
This supplies the surface-level hypothesis of the annulus boundary lemma. -/
theorem isPreconnected_descended_fibre_inter_image
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) (hp : Continuous p) (q : X → Z) (u : Y → Z)
    (hdesc : ∀ a, u (p a) = q a) (V : Set X) (t : Z)
    (hfibre : IsPreconnected ({a | q a = t} ∩ V)) :
    IsPreconnected ({y | u y = t} ∩ (p '' V)) := by
  rw [descended_fibre_inter_image p q u hdesc V t]
  exact hfibre.image p hp.continuousOn

/-- The full-slice frontier criterion on the surface, obtained from
connected slices in a disc-cover coordinate neighbourhood. In the annulus
construction the neighbourhood must contain lifts of the compact seed
and of all leaves in its saturation; those inclusions are explicit. -/
theorem frontier_saturation_eq_endpoint_levels_of_cover_slices
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (D : SingularAnalyticFoliation M)
    (q : unitDisc → ℝ) (u : M → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (hdesc : ∀ a, u (p.projection a) = q a)
    (K : Set M) (V : Set unitDisc) (hV : IsOpen V)
    (hK : K ⊆ p.projection '' V)
    (hA : D.saturation K ⊆ p.projection '' V)
    (hclosed : IsClosed (D.saturation K))
    (hleaf : ∀ x ∈ K, D.leaf x = levelComponent u x)
    (hfibre : ∀ x ∈ K, IsPreconnected ({a | q a = u x} ∩ V))
    {a b : ℝ} (hab : a ≤ b) (hKi : u '' K = Icc a b)
    (hAi : u '' D.saturation K = Icc a b) :
    frontier (D.saturation K) =
      D.saturation K ∩ {x | u x = a ∨ u x = b} := by
  have hlocal := frontier_saturation_inter_of_connected_fibres D u hu ho K
    (p.projection '' V) (p.isOpenMap V hV) hK hclosed hleaf
    (fun x hx => isPreconnected_descended_fibre_inter_image p.projection
      p.holomorphic.continuous q u hdesc V (u x) (hfibre x hx)) hab hKi hAi
  ext x
  constructor
  · intro hx
    have hxA := hclosed.frontier_subset hx
    have hm : x ∈ frontier (D.saturation K) ∩ (p.projection '' V) := ⟨hx, hA hxA⟩
    rw [hlocal] at hm
    exact ⟨hxA, hm.2⟩
  · rintro ⟨hxA, hxlevel⟩
    have hm : x ∈ (p.projection '' V) ∩ {x | u x = a ∨ u x = b} :=
      ⟨hA hxA, hxlevel⟩
    rw [← hlocal] at hm
    exact hm.1

end MCWDClassification
