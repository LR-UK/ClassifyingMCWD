module
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- A finite Jordan target domain DERIVES a global occupied coordinate germ
at every boundary point. The homeomorphism is global; only its domain-side
identity is restricted to an actual open neighborhood. -/
theorem finite_jordan_exists_global_positive_im_domain_germ
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C) {p : ℂ} (hp : p ∈ frontier U) :
    ∃ (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧ IsOpen V ∧ p ∈ V ∧
      ∀ w ∈ V,w ∈ U ↔ 0 < (e w).im := by
  obtain ⟨V,hV,hpV,G,hGp,hG⟩ :=
    exists_jordan_frontier_halfspace_coordinate hU hUc s hJ hdis hfront hp
  let E := EremenkosConjecture.complexPlaneHomeomorph
  let q := G.trans E.symm
  let c := (OpenPartialHomeomorph.ofSet V hV).trans q.toOpenPartialHomeomorph
  have himage : c.IsImage (closure U) {w : ℂ | 0 ≤ w.re} := by
    intro w hw
    change 0 ≤ (E.symm (G w)).re ↔ w ∈ closure U
    exact (hG w hw.1).symm
  have hreg := interior_closure_eq_of_finite_jordan_frontier hU hUc s hJ hdis hfront
  let e := q.trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  refine ⟨e,V,?_,hV,hpV,?_⟩
  · change Complex.I * E.symm (G p) = 0
    rw [hGp]
    change Complex.I * (0 : ℂ) = 0
    exact mul_zero _
  · intro w hw
    have hh := himage.interior (show w ∈ c.source from ⟨hw,mem_univ _⟩)
    rw [hreg,Complex.interior_setOfPred_le_re] at hh
    change 0 < (q w).re ↔ w ∈ U at hh
    change w ∈ U ↔ 0 < (Complex.I * q w).im
    simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using hh.symm
end MCWDClassification
