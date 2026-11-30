module
public import MCWDClassification.JordanHoleSphereComponents
public import MCWDClassification.JordanHoleSphereWitnesses
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped OnePoint
namespace MCWDClassification
/-- Transfer genuine outside-domain witnesses along compact source filling.
A retained Jordan stage regular in G is regular in U as well: if an inner
closed hole were inside U, the DERIVED filling property would put it in G,
contradicting that SAME stage's actual outside-G complementary witness. -/
theorem regular_jordan_stage_witnesses_of_compact_source_filling
    (e : Plane ≃ₜ ℂ) {D Ω : Set Plane} {U G : Set ℂ} (hD : TauCeti.IsJordanCurve D)
    (t : Finset (Set Plane)) (hJ : ∀ C ∈ t,TauCeti.IsJordanCurve C)
    (hCS : ∀ C ∈ t,C ∪ inside C ⊆ inside D)
    (hfilled : ∀ C ∈ t,∀ E ∈ t,C ≠ E → Disjoint (C ∪ inside C) (E ∪ inside E))
    (hcell : Ω = inside D \ ⋃ C ∈ t,C ∪ inside C)
    (hF : frontier Ω = D ∪ ⋃ C ∈ t,C)
    (hclG : closure (e '' Ω) ⊆ G)
    (hregG : ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement G,
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x)
    (hfill : ∀ A : Set ℂ,IsOpen A → IsConnected A → IsCompact (closure A) →
      closure A ⊆ U → frontier A ⊆ G → closure A ⊆ G) :
    ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement U,
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x := by
  classical
  have hwitness : ∀ C ∈ t,∃ p ∈ C ∪ inside C,e p ∉ U := by
    intro C hCt
    by_contra hnone
    have hCU : ∀ p ∈ C ∪ inside C,e p ∈ U := by
      intro p hp
      by_contra hn
      exact hnone ⟨p,hp,hn⟩
    have hJC := hJ C hCt
    let A := e '' inside C
    have hAo : IsOpen A := e.isOpenMap _ (jordan_curve_isSeparating hJC).isOpen_inside
    have hAc : IsConnected A := (jordan_curve_isSeparating hJC).isConnected_inside.image
      e e.continuous.continuousOn
    have hAcl : closure A = e '' (C ∪ inside C) := by
      rw [show A = e '' inside C from rfl,←e.image_closure,closure_jordan_inside hJC]
    have hAk : IsCompact (closure A) := by
      rw [hAcl,←closure_jordan_inside hJC]
      exact (jordan_curve_isSeparating hJC).isBounded_inside.isCompact_closure.image e.continuous
    have hAU : closure A ⊆ U := by
      rw [hAcl]
      rintro _ ⟨p,hp,rfl⟩
      exact hCU p hp
    have hAF : frontier A ⊆ G := by
      rw [show A = e '' inside C from rfl,←e.image_frontier,
        (jordan_curve_isSeparating hJC).frontier_inside]
      rintro _ ⟨p,hp,rfl⟩
      apply hclG
      apply frontier_subset_closure
      rw [←e.image_frontier]
      refine ⟨p,?_,rfl⟩
      rw [hF]
      exact Or.inr (mem_iUnion₂.mpr ⟨C,hCt,hp⟩)
    have hAG := hfill A hAo hAc hAk hAU hAF
    obtain ⟨p,hp⟩ := hJC.isConnected.nonempty
    have hpnot : p ∉ Ω := by
      rw [hcell]
      intro hpΩ
      exact hpΩ.2 (mem_iUnion₂.mpr ⟨C,hCt,Or.inl hp⟩)
    have hpcomp : ((e p : ℂ) : OnePoint ℂ) ∈ sphereComplement (e '' Ω) := by
      rintro ⟨z,⟨q,hq,rfl⟩,hqp⟩
      exact hpnot (e.injective (OnePoint.coe_injective hqp) ▸ hq)
    obtain ⟨y,hyG,hycomp⟩ := hregG _ hpcomp
    rw [sphere_complement_component_eq_filled_jordan_hole e hD t hJ hCS hfilled hcell
      C hCt p (Or.inl hp)] at hycomp
    obtain ⟨z,⟨w,hw,rfl⟩,rfl⟩ := hycomp
    apply hyG
    refine ⟨e w,hAG ?_,rfl⟩
    rw [hAcl]
    exact ⟨w,hw,rfl⟩
  have hh := sphereComplement_regular_of_jordan_hole_witnesses e hD t hJ
    (G := e ⁻¹' U) hwitness
  dsimp only at hh
  rw [←hcell] at hh
  have hback : e '' (e ⁻¹' U) = U := image_preimage_eq _ e.surjective
  rw [hback] at hh
  exact hh
end MCWDClassification
