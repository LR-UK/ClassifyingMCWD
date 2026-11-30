module
public import MCWDClassification.ExtremalLeafBoundary
public import MCWDClassification.RegularLeafPlaques

@[expose] public section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- Full coordinate slices identify the local footprint of a leaf union. -/
theorem saturation_inter_eq_coordinate_band
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ) (K V : Set M)
    (hslice : ∀ x ∈ K, D.leaf x ∩ V = {y | u y = u x} ∩ V) :
    D.saturation K ∩ V = V ∩ u ⁻¹' (u '' K) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hy⟩, hyV⟩
    have he := (hslice x hx) ▸ (show y ∈ D.leaf x ∩ V from ⟨hy, hyV⟩)
    exact ⟨hyV, ⟨x, hx, he.1.symm⟩⟩
  · rintro ⟨hyV, x, hx, he⟩
    have hy : y ∈ D.leaf x ∩ V :=
      (hslice x hx).symm ▸ (show y ∈ {y | u y = u x} ∩ V from ⟨he.symm, hyV⟩)
    exact ⟨⟨x, hx, hy.1⟩, hyV⟩

/-- In a full-slice coordinate neighbourhood the frontier of a closed
leaf union is exactly the endpoint levels of its nonempty coordinate
interval. The geometric neighbourhood must be supplied separately. -/
theorem frontier_saturation_inter_coordinate_neighborhood
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (K V : Set M) (hV : IsOpen V)
    (hclosed : IsClosed (D.saturation K))
    (hslice : ∀ x ∈ K, D.leaf x ∩ V = {y | u y = u x} ∩ V)
    {a b : ℝ} (hab : a ≤ b) (hK : u '' K = Icc a b)
    (hA : u '' D.saturation K = Icc a b) :
    frontier (D.saturation K) ∩ V = V ∩ {x | u x = a ∨ u x = b} := by
  have hband : D.saturation K ∩ V = V ∩ u ⁻¹' Icc a b := by
    rw [saturation_inter_eq_coordinate_band D u K V hslice, hK]
  have hopen : IsOpen (V ∩ u ⁻¹' Ioo a b) := hV.inter (isOpen_Ioo.preimage hu)
  have hsub : V ∩ u ⁻¹' Ioo a b ⊆ D.saturation K := by
    intro x hx
    have hm : x ∈ D.saturation K ∩ V := hband.symm ▸
      (show x ∈ V ∩ u ⁻¹' Icc a b from ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)
    exact hm.1
  have hint : V ∩ u ⁻¹' Ioo a b ⊆ interior (D.saturation K) :=
    interior_maximal hsub hopen
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    have hxA := hclosed.frontier_subset hx
    have hb : u x ∈ Icc a b := by
      rw [← hA]
      exact ⟨x, hxA, rfl⟩
    refine ⟨hxV, ?_⟩
    by_contra hn
    have hne : u x ≠ a ∧ u x ≠ b := not_or.mp hn
    have hlo : a < u x := lt_of_le_of_ne hb.1 (Ne.symm hne.1)
    have hhi : u x < b := lt_of_le_of_ne hb.2 hne.2
    exact hx.2 (hint ⟨hxV, hlo, hhi⟩)
  · rintro ⟨hxV, he⟩
    have hb : u x ∈ Icc a b := by
      rcases he with he | he <;> simp [he, hab]
    have hxA : x ∈ D.saturation K :=
      (hband.symm ▸ (show x ∈ V ∩ u ⁻¹' Icc a b from ⟨hxV, hb⟩)).1
    exact ⟨mem_frontier_of_coordinate_endpoint u ho _ hA hxA he, hxV⟩

/-- Connected coordinate fibres give the slice identity required above.
This is the form applicable to regular inverse-function neighbourhoods. -/
theorem frontier_saturation_inter_of_connected_fibres
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (K V : Set M) (hV : IsOpen V)
    (hKV : K ⊆ V) (hclosed : IsClosed (D.saturation K))
    (hleaf : ∀ x ∈ K, D.leaf x = levelComponent u x)
    (hfibre : ∀ x ∈ K, IsPreconnected ({y | u y = u x} ∩ V))
    {a b : ℝ} (hab : a ≤ b) (hK : u '' K = Icc a b)
    (hA : u '' D.saturation K = Icc a b) :
    frontier (D.saturation K) ∩ V = V ∩ {x | u x = a ∨ u x = b} := by
  apply frontier_saturation_inter_coordinate_neighborhood D u hu ho K V hV hclosed
    _ hab hK hA
  intro x hx
  rw [hleaf x hx]
  exact levelComponent_inter_eq_connected_fibre u V x (hKV hx) (hfibre x hx)

end MCWDClassification
