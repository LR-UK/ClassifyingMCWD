module
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.JordanFilledTopologicalDisc
public import MCWDClassification.ClosedDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- The exact compact core of a two-boundary Jordan domain is homotopy
 equivalent, by literal inclusion in fixed complex coordinates, to an
 actual closed topological disc with one interior point removed. The
 outer disc and puncture are constructed from the original boundary data. -/
theorem two_boundary_jordan_plane_core_puncture_model
    (e : Plane ≃ₜ ℂ) {U : Set Plane}
    (hU : IsOpen U) (hUc : IsConnected U) (hUk : IsCompact (closure U))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) (hcard : s.card = 2) :
    ∃ P : Set ℂ, ∃ p : ℂ, IsClosedTopologicalDisc P ∧ p ∈ interior P ∧
      isHomotopyEquivInclusion (e '' closure U) (P \ {p}) := by
  classical
  obtain ⟨D, hDs, t, hts, _, _, hinside, _, _, hcl, _, hcount⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hJ hdis hfront
  have htcard : t.card = 1 := by omega
  obtain ⟨C, hCt⟩ := Finset.card_eq_one.mp htcard
  have hCtmem : C ∈ t := by rw [hCt]; simp
  have hCJ := hJ C (hts hCtmem)
  let P := e '' (D ∪ inside D)
  let K := e '' (C ∪ inside C)
  have hP : IsClosedTopologicalDisc P := isClosedTopologicalDisc_image_filled_jordan e (hJ D hDs)
  have hK : IsClosedTopologicalDisc K := isClosedTopologicalDisc_image_filled_jordan e hCJ
  have hPint : interior P = e '' inside D := by
    rw [show P = e '' (D ∪ inside D) from rfl, ← e.image_interior,
      ← closure_jordan_inside (hJ D hDs), interior_closure_jordan_inside (hJ D hDs)]
  have hKint : interior K = e '' inside C := by
    rw [show K = e '' (C ∪ inside C) from rfl, ← e.image_interior,
      ← closure_jordan_inside hCJ, interior_closure_jordan_inside hCJ]
  have hKPint : K ⊆ interior P := by
    rw [hPint]
    exact image_mono (hinside C hCtmem)
  have hcore : e '' closure U = P \ interior K := by
    rw [hcl, hCt]
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    rw [hKint, ← Set.image_sdiff e.injective]
  obtain ⟨p, hp, hret⟩ := hK.exists_supported_puncture_retraction
  have hcontain : K \ {p} ⊆ P \ {p} :=
    sdiff_subset_sdiff_left (hKPint.trans interior_subset)
  have hret' := hret (P \ {p}) hcontain (by simp)
  have heq : (P \ {p}) \ interior K = P \ interior K := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, fun hxp => h.2 (hxp ▸ hp)⟩, h.2⟩
  rw [heq, ← hcore] at hret'
  exact ⟨P, p, hP, hKPint (interior_subset hp), hret'⟩

/-- The punctured-disc homotopy model for the actual closure of a complex
plane domain with exactly two disjoint Jordan boundary curves. -/
theorem two_boundary_jordan_core_puncture_model
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) (hcard : s.card = 2) :
    ∃ P : Set ℂ, ∃ p : ℂ, IsClosedTopologicalDisc P ∧ p ∈ interior P ∧
      isHomotopyEquivInclusion (closure U) (P \ {p}) := by
  classical
  let e := EremenkosConjecture.complexPlaneHomeomorph
  let W := e '' U
  let t := s.image (fun C => e '' C)
  have hWopen : IsOpen W := e.isOpenMap U hU
  have hWconn : IsConnected W := hUc.image e e.continuous.continuousOn
  have hWcl : closure W = e '' closure U := (e.image_closure U).symm
  have hWcompact : IsCompact (closure W) := hWcl.symm ▸ hUk.image e.continuous
  have hJt : ∀ C ∈ t, TauCeti.IsJordanCurve C := by
    intro C hCt
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    exact (hJ D hDs).image e.continuous.continuousOn e.injective.injOn
  have hdist : ∀ C ∈ t, ∀ D ∈ t, C ≠ D → Disjoint C D := by
    intro C hCt D hDt hCD
    obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hCt
    obtain ⟨B, hBs, rfl⟩ := Finset.mem_image.mp hDt
    have hAB : A ≠ B := fun h => hCD (congrArg (fun T : Set ℂ => e '' T) h)
    apply disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hbeq : b = a := e.injective hba
    subst b
    exact disjoint_left.mp (hdis A hAs B hBs hAB) ha hb
  have hfrontt : frontier W = ⋃ C ∈ t, C := by
    rw [← e.image_frontier, hfront]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr
        ⟨e '' C, Finset.mem_image.mpr ⟨C, hCs, rfl⟩, mem_image_of_mem e hzC⟩
    · intro hx
      obtain ⟨D, hDt, hxD⟩ := mem_iUnion₂.mp hx
      obtain ⟨C, hCs, rfl⟩ := Finset.mem_image.mp hDt
      obtain ⟨z, hzC, rfl⟩ := hxD
      exact ⟨z, mem_iUnion₂.mpr ⟨C, hCs, hzC⟩, rfl⟩
  have hback : e.symm '' closure W = closure U := by
    rw [hWcl]
    simp only [image_image, e.symm_apply_apply, image_id']
  have htcard : t.card = 2 := by
    rw [Finset.card_image_of_injective s e.injective.image_injective]
    exact hcard
  obtain ⟨P, p, hP, hp, hret⟩ := two_boundary_jordan_plane_core_puncture_model e.symm
    hWopen hWconn hWcompact t hJt hdist hfrontt htcard
  rw [hback] at hret
  exact ⟨P, p, hP, hp, hret⟩

end MCWDClassification
