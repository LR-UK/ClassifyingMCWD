module
public import MCWDClassification.RegularFoliationRefinement
public import Mathlib.Topology.Connected.Clopen
/-! # Continuation along a leaf in the local separation argument

Source: source/MCWD.pdf, singular-foliation preliminaries and the author's
local separation argument for uniqueness. Supporting coordinate and
connected-path facts do not assume harmonicity of competing foliations.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

/-- A continuous transverse height cannot leave zero if every nonzero
level is locally constant. This is the connected-path step of the
author's local separation argument. -/
theorem continuous_height_eq_zero_of_locally_constant_off_zero
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (h : T → ℝ) (hh : Continuous h) (a : T) (ha : h a = 0)
    (hloc : ∀ x, h x ≠ 0 → ∀ᶠ y in 𝓝 x, h y = h x) :
    ∀ x, h x = 0 := by
  intro x
  by_contra hx
  let S : Set T := {y | h y = h x}
  have hSc : IsClosed S := isClosed_eq hh continuous_const
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hy0 : h y ≠ 0 := by
      change h y = h x at hy
      rwa [hy]
    filter_upwards [hloc y hy0] with z hz
    exact hz.trans hy
  have hSu : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ ⟨x, rfl⟩
  have haS : a ∈ S := hSu.symm ▸ mem_univ a
  exact hx (haS.symm.trans ha)

end MCWDClassification
