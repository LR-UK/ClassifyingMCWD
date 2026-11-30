module
public import MCWDClassification.JordanFrontierHalfSpace
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- The existing closed half-space model, expressed in fixed complex
coordinates as an actual open partial homeomorphism. -/
theorem exists_jordan_closure_halfplane_chart
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) {p : ℂ} (hp : p ∈ frontier U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      e.IsImage (closure U) {w : ℂ | 0 ≤ w.re} := by
  obtain ⟨V,hV,hpV,G,hGp,hG⟩ :=
    exists_jordan_frontier_halfspace_coordinate hU hUc s hJ hdis hfront hp
  let E := EremenkosConjecture.complexPlaneHomeomorph
  let F := G.trans E.symm
  let e := (OpenPartialHomeomorph.ofSet V hV).trans F.toOpenPartialHomeomorph
  refine ⟨e,⟨hpV,mem_univ _⟩,?_,?_⟩
  · change E.symm (G p) = 0
    rw [hGp]
    rfl
  · intro w hw
    change 0 ≤ (E.symm (G w)).re ↔ w ∈ closure U
    change 0 ≤ (G w) 0 ↔ w ∈ closure U
    exact (hG w hw.1).symm

/-- The SAME finite-Jordan-boundary connected open domain is regular open.
This is derived from the actual local closed half-plane charts, excluding
hidden slits; it is not a new hypothesis on the domain. -/
theorem interior_closure_eq_of_finite_jordan_frontier
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) : interior (closure U) = U := by
  apply Subset.antisymm
  · intro p hp
    by_contra hpU
    have hpf : p ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨interior_subset hp,hpU⟩
    obtain ⟨e,hpe,hzero,himage⟩ :=
      exists_jordan_closure_halfplane_chart hU hUc s hJ hdis hfront hpf
    have hpos := (himage.interior hpe).mpr hp
    rw [Complex.interior_setOfPred_le_re] at hpos
    change 0 < (e p).re at hpos
    simp [hzero] at hpos
  · exact interior_maximal subset_closure hU

/-- The actual connected target has a one-sided OPEN half-plane chart at
every frontier point, including polygon vertices. The side is normalized
to the negative real half-plane. -/
theorem exists_jordan_domain_open_halfplane_chart
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) {p : ℂ} (hp : p ∈ frontier U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source, w ∈ U ↔ (e w).re < 0 := by
  obtain ⟨q,hpq,hzero,himage⟩ :=
    exists_jordan_closure_halfplane_chart hU hUc s hJ hdis hfront hp
  have hreg := interior_closure_eq_of_finite_jordan_frontier hU hUc s hJ hdis hfront
  let e := q.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph
  refine ⟨e,⟨hpq,mem_univ _⟩,?_,?_⟩
  · change -q p = 0
    simp [hzero]
  · intro w hw
    have h := himage.interior hw.1
    rw [hreg,Complex.interior_setOfPred_le_re] at h
    change 0 < (q w).re ↔ w ∈ U at h
    change w ∈ U ↔ (-q w).re < 0
    rw [Complex.neg_re]
    exact h.symm.trans (by constructor <;> intro h <;> linarith)

/-- An exact one-sided local domain chart makes the boundary point an
actual exterior-approach point. No global regular-open premise is used. -/
theorem not_mem_interior_closure_of_open_halfplane_chart
    {W : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ e.source) (hzero : e p = 0)
    (hW : ∀ w ∈ e.source, w ∈ W ↔ (e w).re < 0) :
    p ∉ interior (closure W) := by
  have himage : e.IsImage W {w : ℂ | w.re < 0} := by
    intro w hw
    exact (hW w hw).symm
  intro hpint
  have h := (himage.closure.interior hp).mpr hpint
  rw [Complex.closure_setOfPred_re_lt,Complex.interior_setOfPred_re_le] at h
  change (e p).re < 0 at h
  simp [hzero] at h

end MCWDClassification
