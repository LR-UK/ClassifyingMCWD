module
public import MCWDClassification.JordanDomainBoundaryEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- A genuine compact connected Jordan-bordered plane closure has Euler
characteristic two minus its exact number of boundary curves. Its finite
homology and all decomposition identities are proved from the original
open-domain/frontier assumptions. -/
theorem jordan_closure_euler_eq_two_sub_boundary_card
    (k : Type) [Field k] {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) :
    finiteHomologyType k (TopCat.of ↥(closure U)) ∧
      eulerChar k (TopCat.of ↥(closure U)) = 2 - (s.card : ℤ) := by
  classical
  have hfinite := finiteHomologyType_jordan_closure k hU hUc hUk s hJ hdis hfront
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
  have hHback : finiteHomologyType k (TopCat.of ↥(e.symm '' closure W)) := by
    rw [hback]
    exact hfinite
  have hχ := jordan_domain_plane_euler_of_finite_homology k e.symm
    hWopen hWconn hWcompact t hJt hdist hfrontt hHback
  have htcard : t.card = s.card := Finset.card_image_of_injective s e.injective.image_injective
  rw [hback, htcard] at hχ
  exact ⟨hfinite, hχ⟩

end MCWDClassification
