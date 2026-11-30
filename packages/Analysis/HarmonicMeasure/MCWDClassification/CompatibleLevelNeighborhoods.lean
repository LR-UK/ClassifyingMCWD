module
public import MCWDClassification.LevelSliceHomeomorph
public import MCWDClassification.RegularHarmonicPotential

@[expose] public section
open Set Function Filter Metric InnerProductSpace
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Connectedness of a target level slice pulls back through the local
inverse; a second independent source-fibre assumption is unnecessary. -/
theorem isPreconnected_source_level_slice
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → ℝ) (v : Y → ℝ)
    (hrec : ∀ x ∈ e.source, u x = v (e x)) (t : ℝ)
    (ht : IsPreconnected ({y | v y = t} ∩ e.target)) :
    IsPreconnected ({x | u x = t} ∩ e.source) := by
  have he : e.symm '' ({y | v y = t} ∩ e.target) =
      {x | u x = t} ∩ e.source := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, e.map_target hy.2⟩
      change u (e.symm y) = t
      rw [hrec _ (e.map_target hy.2), e.right_inv hy.2]
      exact hy.1
    · intro hx
      refine ⟨e x, ⟨(hrec x hx.2).symm.trans hx.1, e.map_source hx.2⟩,
        e.left_inv hx.2⟩
  rw [← he]
  exact ht.image e.symm (e.continuousOn_symm.mono inter_subset_right)

/-- A regular harmonic coordinate has a connected level slice in an
arbitrarily small prescribed open neighbourhood. -/
theorem exists_regular_harmonic_connected_slice
    (v : ℂ → ℝ) (z : ℂ) (hv : HarmonicAt v z)
    (hreg : fderiv ℝ v z ≠ 0) (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      IsPreconnected ({y | v y = v z} ∩ V) := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, fderiv ℝ v z d ≠ 0 := by
    by_contra hn
    apply hreg
    ext d
    exact not_ne_iff.mp (fun h => hn ⟨d, h⟩)
  obtain ⟨r, q, hr, hrU, hq, hqd, hread⟩ :=
    exists_regular_harmonic_imaginary_potential v z d hv hd U (hU.mem_nhds hz)
  obtain ⟨V, hV, hzV, hVr, hconn⟩ := exists_regular_potential_connected_fibres
    q z (hq z (mem_ball_self hr)) hqd (ball z r) isOpen_ball (mem_ball_self hr)
  refine ⟨V, hV, hzV, hVr.trans hrU, ?_⟩
  have he : {y | v y = v z} ∩ V = {y | (q y).im = (q z).im} ∩ V := by
    ext y
    constructor <;> rintro ⟨hy, hyV⟩
    · exact ⟨by simpa only [mem_ofPred_eq, hread y (hVr hyV), hread z (mem_ball_self hr)] using hy, hyV⟩
    · exact ⟨by simpa only [mem_ofPred_eq, hread y (hVr hyV), hread z (mem_ball_self hr)] using hy, hyV⟩
  rw [he]
  exact hconn z

/-- The regular harmonic target coordinate supplies both connected-fibre
neighbourhoods needed by the leaf local-homeomorphism assembly. -/
theorem exists_compatible_regular_level_neighborhood
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (u : X → ℝ) (v : ℂ → ℝ)
    (hrec : ∀ x ∈ e.source, u x = v (e x)) (a : X) (ha : a ∈ e.source)
    (hv : HarmonicAt v (e a)) (hreg : fderiv ℝ v (e a) ≠ 0) :
    ∃ E : OpenPartialHomeomorph X ℂ, (E : X → ℂ) = e ∧ a ∈ E.source ∧
      E.source ⊆ e.source ∧
      IsPreconnected ({x | u x = u a} ∩ E.source) ∧
      IsPreconnected ({y | v y = v (e a)} ∩ E.target) := by
  obtain ⟨V, hV, haV, hVt, hconn⟩ := exists_regular_harmonic_connected_slice
    v (e a) hv hreg e.target e.open_target (e.map_source ha)
  let E := (e.symm.restr V).symm
  have hEt : E.target = V := by
    change (e.symm.restr V).source = V
    rw [e.symm.restr_source' V hV]
    exact inter_eq_right.mpr hVt
  have hEs : E.source = e.source ∩ e ⁻¹' V := by
    simp only [E, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restr_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hV.interior_eq]
  have hEe : (E : X → ℂ) = e := by funext x; rfl
  have hsub : E.source ⊆ e.source := by rw [hEs]; exact inter_subset_left
  have hrecE : ∀ x ∈ E.source, u x = v (E x) := by
    intro x hx
    rw [hEe]
    exact hrec x (hsub hx)
  have ht : IsPreconnected ({y | v y = v (e a)} ∩ E.target) := by
    simpa only [hEt] using hconn
  refine ⟨E, hEe, ?_, hsub, ?_, ht⟩
  · rw [hEs]
    exact ⟨ha, haV⟩
  · apply isPreconnected_source_level_slice E u v hrecE (u a)
    simpa only [hrec a ha] using ht

end MCWDClassification
