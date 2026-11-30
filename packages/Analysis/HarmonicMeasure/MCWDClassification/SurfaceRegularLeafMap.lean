module
public import MCWDClassification.SurfaceRegularLocalInverse
public import MCWDClassification.CompatibleLevelNeighborhoods
public import MCWDClassification.LeafLocalHomeomorph

@[expose] public section
open Set Function Filter InnerProductSpace
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

omit [IsManifold 𝓘(ℂ) 1 N] in
/-- A regular surface harmonic level has connected slices in arbitrarily
small open neighbourhoods, by its harmonic chart reading. -/
theorem exists_surface_regular_connected_slice
    (v : N → ℝ) (x : N) (hv : RiemannDynamics.MHarmonicAt v x)
    (hr : fderiv ℝ (v ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (U : Set N) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set N, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      IsPreconnected ({y | v y = v x} ∩ V) := by
  let c := chartAt ℂ x
  let e := c.restr U
  have he : (e : N → ℂ) = c := rfl
  have hes : e.source = c.source ∩ U := c.restr_source' U hU
  have hxe : x ∈ e.source := by rw [hes]; exact ⟨mem_chart_source ℂ x, hx⟩
  have hrec : ∀ y ∈ e.source, v y = (v ∘ c.symm) (e y) := by
    intro y hy
    rw [hes] at hy
    simp only [he, comp_apply, c.left_inv hy.1]
  obtain ⟨E, hE, hxE, hsub, hconn, _⟩ :=
    exists_compatible_regular_level_neighborhood e v (v ∘ c.symm) hrec x hxe hv hr
  refine ⟨E.source, E.open_source, hxE, ?_, hconn⟩
  intro y hy
  have hy' := hsub hy
  rw [hes] at hy'
  exact hy'.2

omit [IsManifold 𝓘(ℂ) 1 M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 N] in
/-- Shrink an ambient surface inverse to compatible connected level slices. -/
theorem exists_surface_compatible_level_neighborhood
    (e : OpenPartialHomeomorph M N) (u : M → ℝ) (v : N → ℝ)
    (hrec : ∀ y ∈ e.source, u y = v (e y)) (x : M) (hx : x ∈ e.source)
    (hv : RiemannDynamics.MHarmonicAt v (e x))
    (hr : fderiv ℝ (v ∘ (chartAt ℂ (e x)).symm) (chartAt ℂ (e x) (e x)) ≠ 0) :
    ∃ E : OpenPartialHomeomorph M N, (E : M → N) = e ∧ x ∈ E.source ∧
      IsPreconnected ({y | u y = u x} ∩ E.source) ∧
      IsPreconnected ({y | v y = v (e x)} ∩ E.target) := by
  obtain ⟨V, hV, hxV, hVt, hconn⟩ := exists_surface_regular_connected_slice
    v (e x) hv hr e.target e.open_target (e.map_source hx)
  let E := (e.symm.restr V).symm
  have hEt : E.target = V := by
    change (e.symm.restr V).source = V
    rw [e.symm.restr_source' V hV]
    exact inter_eq_right.mpr hVt
  have hEs : E.source = e.source ∩ e ⁻¹' V := by
    simp only [E, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restr_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hV.interior_eq]
  have hEe : (E : M → N) = e := by funext y; rfl
  have hsub : E.source ⊆ e.source := by rw [hEs]; exact inter_subset_left
  have hrecE : ∀ y ∈ E.source, u y = v (E y) := by
    intro y hy
    rw [hEe]
    exact hrec y (hsub hy)
  have ht : IsPreconnected ({y | v y = v (e x)} ∩ E.target) := by
    simpa only [hEt] using hconn
  refine ⟨E, hEe, ?_, ?_, ht⟩
  · rw [hEs]; exact ⟨hx, hxV⟩
  · apply isPreconnected_source_level_slice E u v hrecE (u x)
    simpa only [hrec x hx] using ht

/--Source: source/MCWD.pdf.                    
                                                                      -/
theorem isLocalHomeomorph_surface_regular_levelLeafMap
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ y, u y = v (f y)) (a : M)
    (hv : ∀ x ∈ levelComponent u a, RiemannDynamics.MHarmonicAt v (f x))
    (hu : ∀ x ∈ levelComponent u a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    IsLocalHomeomorph (levelLeafMap f u v hf.continuous hrec a) := by
  apply isLocalHomeomorph_levelLeafMap_of_connected_fibres
  intro x hx
  obtain ⟨e, hxe, he⟩ := surface_local_homeomorph_of_regular_level_recurrence
    f hf u v hrec x (hv x hx) (hu x hx)
  have hrec' : ∀ y ∈ e.source, u y = v (e y) := by
    intro y _; rw [he]; exact hrec y
  have hv' : RiemannDynamics.MHarmonicAt v (e x) := by rw [he]; exact hv x hx
  have hr : fderiv ℝ (v ∘ (chartAt ℂ (e x)).symm) (chartAt ℂ (e x) (e x)) ≠ 0 := by
    rw [he]
    exact (surface_regular_level_recurrence f hf u v hrec x (hv x hx) (hu x hx)).2
  obtain ⟨E, hE, hxE, hs, ht⟩ :=
    exists_surface_compatible_level_neighborhood e u v hrec' x hxe hv' hr
  exact ⟨E, hE.trans he, hxE, hs, by simpa only [he] using ht⟩

/-- Properness and a compact target leaf upgrade the regular leaf restriction
to a covering map, as in the author's revised Proposition 5.3 argument. -/
theorem isCoveringMap_surface_regular_levelLeafMap
    [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (u : M → ℝ) (v : N → ℝ) (huc : Continuous u)
    (hrec : ∀ y, u y = v (f y)) (a : M)
    (hv : ∀ x ∈ levelComponent u a, RiemannDynamics.MHarmonicAt v (f x))
    (hu : ∀ x ∈ levelComponent u a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (ht : IsCompact (levelComponent v (f a))) :
    IsCoveringMap (levelLeafMap f u v hf.continuous hrec a) := by
  exact isCoveringMap_levelLeafMap_of_isLocalHomeomorph f u v hp huc hrec a ht
    (isLocalHomeomorph_surface_regular_levelLeafMap f hf u v hrec a hv hu)

end MCWDClassification
