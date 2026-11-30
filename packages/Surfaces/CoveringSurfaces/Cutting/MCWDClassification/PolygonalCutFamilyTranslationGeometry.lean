module
public import MCWDClassification.CutComponentHomeomorphTransport
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- The SAME actual cut family translates with exact cardinality, proper
endpoint incidences, polygonality and disjointness. The literal complement
is the translated original complement, so its existing cells transport. -/
theorem polygonal_cut_family_translation_geometry
    {Ω : Set Plane} (T : Finset (Set Plane))
    (hgeom : ∀ P ∈ T,∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧
      IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
      P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω)
    (hpair : ∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q)
    (a : Plane) :
    let H := Homeomorph.addRight a
    let T' := T.image (fun P => H '' P)
    T'.card = T.card ∧
      (∀ P ∈ T',∃ p ∈ frontier (H '' Ω),∃ q ∈ frontier (H '' Ω),p ≠ q ∧
        IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ H '' Ω ∧
        P ∩ frontier (H '' Ω) = {p,q} ∧ P ⊆ closure (H '' Ω)) ∧
      (∀ P ∈ T',∀ Q ∈ T',P ≠ Q → Disjoint P Q) ∧ IsClosed (⋃ P ∈ T',P) ∧
      H '' (Ω \ ⋃ P ∈ T,P) = (H '' Ω) \ ⋃ P ∈ T',P := by
  classical
  dsimp only
  let H : Plane ≃ₜ Plane := Homeomorph.addRight a
  let T' := T.image (fun P => H '' P)
  have hgeom' : ∀ P ∈ T',∃ p ∈ frontier (H '' Ω),∃ q ∈ frontier (H '' Ω),p ≠ q ∧
      IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ H '' Ω ∧
      P ∩ frontier (H '' Ω) = {p,q} ∧ P ⊆ closure (H '' Ω) := by
    intro Q hQ
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨p,hp,q,hq,hpq,hpoly,harc,hin,hmeet,hcl⟩ := hgeom P hP
    refine ⟨H p,?_,H q,?_,H.injective.ne hpq,isPolygonal_image_addRight hpoly a,
      arc_between_image_homeomorph H harc,?_,?_,?_⟩
    · rw [←H.image_frontier]
      exact mem_image_of_mem H hp
    · rw [←H.image_frontier]
      exact mem_image_of_mem H hq
    · rw [←image_pair,←image_sdiff H.injective]
      exact image_mono hin
    · rw [←H.image_frontier,←image_inter H.injective,hmeet,image_pair]
    · rw [←H.image_closure]
      exact image_mono hcl
  have hpair' : ∀ P ∈ T',∀ Q ∈ T',P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hPQ
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hQ
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have he : y = x := H.injective hyx
    subst y
    exact disjoint_left.mp (hpair A hA B hB (fun heq => hPQ (congrArg (fun C => H '' C) heq))) hx hy
  refine ⟨?_,hgeom',hpair',?_,?_⟩
  · exact Finset.card_image_of_injOn H.injective.image_injective.injOn
  · apply isClosed_biUnion_finset
    intro P hP
    obtain ⟨p,_,q,_,_,_,ha,_⟩ := hgeom' P hP
    exact ha.isArc.isClosed
  · rw [image_sdiff H.injective,homeomorph_finite_family_union_image H T]

end MCWDClassification
