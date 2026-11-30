module
public import MCWDClassification.CoordinateConnectedFibres
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A regular holomorphic potential supplies the actual local coordinate
and connected imaginary-level neighbourhood, inside any prescribed open set. -/
theorem exists_regular_potential_connected_fibres
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ x, IsPreconnected ({y | (q y).im = (q x).im} ∩ V) := by
  have hstrict := hq.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hstrict.toOpenPartialHomeomorph q
  have hze : z ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hzrestr : z ∈ (e.restr U).source := by
    rw [e.restr_source' U hU]
    exact ⟨hze, hz⟩
  obtain ⟨V, hVo, hzV, hVs, hV⟩ :=
    exists_coordinate_neighbourhood_connected_fibres (e.restr U) z hzrestr
  refine ⟨V, hVo, hzV, ?_, ?_⟩
  · intro x hx
    have hs := hVs hx
    rw [e.restr_source' U hU] at hs
    exact hs.2
  · intro x
    simpa [e] using hV x

/-- Equal connected leaves give the local scalar-level implication near a
regular holomorphic potential. No connected-fibre premise remains here. -/
theorem exists_local_levels_of_regular_potential
    (q : ℂ → ℂ) (u v : ℂ → ℝ) (z : ℂ)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U)
    (hu : ∀ x ∈ U, u x = (q x).im)
    (hleaves : ∀ x, levelComponent u x = levelComponent v x) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y := by
  obtain ⟨V, hVo, hzV, hVU, hf⟩ :=
    exists_regular_potential_connected_fibres q z hq hd U hU hz
  refine ⟨V, hVo, hzV, hVU, local_levels_of_equal_levelComponents u v V ?_ hleaves⟩
  intro x hx
  have he : {y | u y = u x} ∩ V = {y | (q y).im = (q x).im} ∩ V := by
    ext y
    constructor <;> rintro ⟨h, hy⟩
    · exact ⟨by simpa only [mem_ofPred_eq, hu y (hVU hy), hu x (hVU hx)] using h, hy⟩
    · exact ⟨by simpa only [mem_ofPred_eq, hu y (hVU hy), hu x (hVU hx)] using h, hy⟩
  rw [he]
  exact hf x

end MCWDClassification

